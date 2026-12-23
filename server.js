import fs from "node:fs";
import fsp from "node:fs/promises";
import path from "node:path";
import crypto from "node:crypto";
import os from "node:os";
import { execFile, spawnSync } from "node:child_process";
import { promisify } from "node:util";
import { fileURLToPath } from "node:url";

import express from "express";
import compression from "compression";
import cookieParser from "cookie-parser";
import multer from "multer";
import archiver from "archiver";

const execFileAsync = promisify(execFile);
const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

// Load .env if present (without overriding existing env vars)
function loadDotenv() {
  const envPath = path.join(__dirname, ".env");
  if (!fs.existsSync(envPath)) return;
  for (const raw of fs.readFileSync(envPath, "utf8").split(/\r?\n/)) {
    const line = raw.trim();
    if (!line || line.startsWith("#") || !line.includes("=")) continue;
    const idx = line.indexOf("=");
    const k = line.slice(0, idx).trim();
    const v = line.slice(idx + 1).trim().replace(/^["']|["']$/g, "");
    if (k && !(k in process.env)) process.env[k] = v;
  }
}
loadDotenv();

const env = (k, def = "") => (process.env[k] ?? def);
const readSecret = (varName, fileVar, minLen = 8) => {
  if (env(varName)) return env(varName).trim();
  const fp = env(fileVar);
  if (fp && fs.existsSync(fp)) {
    const text = fs.readFileSync(fp, "utf8").trim();
    const m = text.match(new RegExp(`\\S{${minLen},}`));
    return m ? m[0] : text.replace(/^["']|["']$/g, "");
  }
  return "";
};

// ------------------------------------------------------------------ config
const ROOT = __dirname;
const WEB = path.join(ROOT, "web");
const FONTS_DIR = path.join(ROOT, "fonts");
const DATA_DIR = path.resolve(env("PEAKCUT_DATA") || path.join(ROOT, "data"));
const USERS_DIR = path.join(DATA_DIR, "users");
const TMP_DIR = path.join(DATA_DIR, "tmp");
const UPLOADS_DIR = path.join(TMP_DIR, "uploads");
for (const d of [DATA_DIR, USERS_DIR, TMP_DIR, UPLOADS_DIR]) {
  fs.mkdirSync(d, { recursive: true });
}

const PORT = Number(env("PORT") || env("PEAKCUT_PORT") || 3000);
const HOST = env("PEAKCUT_HOST") || "0.0.0.0";
const PUBLIC_URL = (env("PEAKCUT_PUBLIC_URL") || `http://127.0.0.1:${PORT}`).replace(/\/+$/, "");
const HTTPS = PUBLIC_URL.startsWith("https://");
const ACCOUNTS = env("PEAKCUT_ACCOUNTS", "0") === "1";
const VERIFY_EMAIL = env("PEAKCUT_VERIFY_EMAIL", "0") === "1";
const SESSION_DAYS = Number(env("PEAKCUT_SESSION_DAYS", "30")) || 30;
const COOKIE = "peakcut_session";
const NONE_LIMIT = 10_000_000;
const numLimit = (name, def = "0") => {
  const v = Number(env(name) || def);
  return !Number.isFinite(v) || v <= 0 ? NONE_LIMIT : v;
};

const MAX_UPLOAD_MB = Math.floor(numLimit("PEAKCUT_MAX_UPLOAD_MB", "500"));
const UPLOAD_PART_MB = Math.max(5, Number(env("PEAKCUT_UPLOAD_PART_MB", "40")) || 40);
const MAX_ACTIVE_JOBS_PER_USER = Math.floor(numLimit("PEAKCUT_MAX_JOBS_PER_USER", "5"));
const MAX_USER_GB = numLimit("PEAKCUT_MAX_USER_GB", "0");
const MAX_CREATORS = Math.floor(numLimit("PEAKCUT_MAX_CREATORS", "0"));
const MIN_FREE_DISK_GB = Number(env("PEAKCUT_MIN_FREE_DISK_GB", "1")) || 1;
const REPO_URL = env("PEAKCUT_REPO_URL", "https://github.com/toohau/PeakCut").trim();
const FOLLOW_URL = env("PEAKCUT_FOLLOW_URL", "").trim();
const CONTACT_EMAIL = env("PEAKCUT_CONTACT_EMAIL", "").trim();
const LEGAL_NAME = env("PEAKCUT_LEGAL_NAME", "").trim();
const LEGAL_COUNTRY = env("PEAKCUT_LEGAL_COUNTRY", "").trim();
const ALLOWED_SITES = env("PEAKCUT_ALLOWED_SITES", "youtube.com,youtu.be,twitch.tv,kick.com")
  .split(",")
  .map((s) => s.trim().toLowerCase())
  .filter(Boolean);

const VIDEO_TYPES = new Set([".mp4", ".mov", ".mkv", ".webm", ".m4v", ".ts", ".flv"]);
const OUT_W = 1080;
const OUT_H = 1920;
const OUT_FPS = 30;
const BOOT = (Math.floor(Date.now() / 1000) % 100000).toString(16);

const STYLES = {
  bounce: { label: "Bounce" },
  hype: { label: "Hype" },
  clean: { label: "Clean" },
};
const LAYOUTS = {
  blur: "Full frame + blurred fill",
  zoom: "Zoomed in + blurred fill",
  crop: "Fill the screen (centre crop)",
  left: "Fill the screen, keep the left side",
  right: "Fill the screen, keep the right side",
  fit: "Full frame on black",
  split: "Split screen: left half on top, right half below (two people)",
  gameplay: "Gameplay fills the screen, facecam in the corner",
};

const PLATFORM_NAMES = { youtube: "YouTube", instagram: "Instagram", tiktok: "TikTok" };
const CREATOR_PLATFORMS = ["youtube", "twitch", "kick"];

function hasTool(name) {
  try {
    const r = spawnSync("which", [name], { stdio: "ignore" });
    return r.status === 0;
  } catch {
    return false;
  }
}
const HAS_FFMPEG = hasTool("ffmpeg");
const HAS_FFPROBE = hasTool("ffprobe");
const HAS_YTDLP = hasTool("yt-dlp");
const NO_FFMPEG = !(HAS_FFMPEG && HAS_FFPROBE);
const FFMPEG_HELP =
  "PeakCut needs ffmpeg to work on video, and it isn't installed on this computer yet. Run: sudo apt install ffmpeg";

// ------------------------------------------------------------------ in-memory stores
const users = new Map();        // id -> user
const usersByEmail = new Map(); // email -> user id
const sessions = new Map();     // tokenHash -> { userId, createdAt }
const versions = new Map();     // userId -> integer counter
const creatorsMap = new Map();  // userId -> Map<cid, creator>
const creatorLogs = new Map();  // `${uid}:${cid}` -> [{ t, msg }]
const jobsMap = new Map();      // jobId -> job
const userJobs = new Map();     // userId -> Set<jobId>
const accountsMap = new Map();  // userId -> Map<aid, account>
const settingsMap = new Map();  // userId -> settings object
const postsList = [];           // array of post objects
const usageRecords = [];        // array of { user_id, t, tokens_in, tokens_out, purpose, creator, place }
const notificationsMap = new Map(); // userId -> array
const feedbackList = [];        // array
const adminLog = [];            // array
const attempts = new Map();     // rate limit key -> array of timestamps
const uploadsMap = new Map();   // upid -> meta
const appsSaved = new Map();    // platformAppName -> { id, secret }
let ytCookiesSaved = { saved: false, updated: 0 };
let storagePending = "";
let queueEpoch = 0;

let nextFeedbackId = 1;

// Local built-in owner for non-accounts mode
const LOCAL_USER = {
  id: "local_owner",
  email: "owner@localhost",
  name: "Owner",
  password_hash: "",
  google_sub: "",
  is_admin: true,
  disabled: false,
  verified: true,
  created_at: Date.now() / 1000,
  last_seen: Date.now() / 1000,
  photo: 0,
};
users.set(LOCAL_USER.id, LOCAL_USER);
usersByEmail.set(LOCAL_USER.email, LOCAL_USER.id);

const nowSec = () => Date.now() / 1000;
const dayKey = (t = nowSec()) => new Date(t * 1000).toISOString().slice(0, 10);
const bump = (uid) => {
  if (!uid) return;
  versions.set(uid, (versions.get(uid) || 0) + 1);
};
const userVersion = (uid) => versions.get(uid) || 0;

const sha256 = (s) => crypto.createHash("sha256").update(String(s)).digest("hex");

function hashPassword(password) {
  const salt = crypto.randomBytes(16);
  const derived = crypto.scryptSync(password, salt, 32, { N: 16384, r: 8, p: 1 });
  return `scrypt$16384$8$1$${salt.toString("hex")}$${derived.toString("hex")}`;
}
function verifyPassword(password, stored) {
  try {
    const [, n, r, p, saltHex, hHex] = String(stored).split("$");
    const got = crypto.scryptSync(password, Buffer.from(saltHex, "hex"), 32, {
      N: Number(n),
      r: Number(r),
      p: Number(p),
    });
    const exp = Buffer.from(hHex, "hex");
    return got.length === exp.length && crypto.timingSafeEqual(got, exp);
  } catch {
    return false;
  }
}

function publicUser(u) {
  if (!u) return null;
  return {
    id: u.id,
    email: u.email,
    name: u.name || u.email.split("@")[0],
    is_admin: Boolean(u.is_admin),
    role: u.is_admin ? "admin" : "user",
    has_password: Boolean(u.password_hash),
    google: Boolean(u.google_sub),
    created_at: u.created_at,
    verified: VERIFY_EMAIL ? Boolean(u.verified) : true,
    photo: u.photo || 0,
  };
}

function throttle(key, limit, windowSec, msg = "Too many attempts. Wait a few minutes and try again.") {
  const now = nowSec();
  const k = String(key).slice(0, 200);
  if (attempts.size > 20000) {
    for (const [ak, arr] of attempts.entries()) {
      if (!arr.length || arr[arr.length - 1] < now - 3600) attempts.delete(ak);
    }
  }
  const arr = (attempts.get(k) || []).filter((t) => t >= now - windowSec);
  if (arr.length >= limit) {
    const err = new Error(msg);
    err.status = 429;
    throw err;
  }
  arr.push(now);
  attempts.set(k, arr);
}

function siteAllowed(rawUrl) {
  try {
    const u = new URL(String(rawUrl || "").trim());
    if (u.protocol !== "http:" && u.protocol !== "https:") return false;
    const host = u.hostname.toLowerCase();
    return ALLOWED_SITES.some((s) => host === s || host.endsWith("." + s));
  } catch {
    return false;
  }
}

function platformKey(rawUrl) {
  try {
    const s = String(rawUrl || "").trim();
    const u = new URL(s.includes("://") ? s : `https://${s}`);
    const h = u.hostname.toLowerCase();
    if (h.includes("youtube") || h === "youtu.be") return "youtube";
    if (h.includes("twitch")) return "twitch";
    if (h.includes("kick")) return "kick";
  } catch {}
  return "";
}

function normalizeUrl(raw) {
  const s = String(raw || "").trim();
  if (!s) return "";
  return s.includes("://") ? s : `https://${s}`;
}

function cleanHook(v) {
  return String(v ?? "")
    .replace(/[\x00-\x1f\x7f]+/g, " ")
    .replace(/\s+/g, " ")
    .trim()
    .slice(0, 60);
}
function cleanDescription(v) {
  return String(v ?? "")
    .replace(/\r\n/g, "\n")
    .replace(/\r/g, "\n")
    .replace(/[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]+/g, " ")
    .trim()
    .slice(0, 2000);
}

function userDir(uid) {
  if (!/^[A-Za-z0-9_]{6,40}$/.test(String(uid || ""))) throw new Error("bad user id");
  return path.join(USERS_DIR, uid);
}

// ------------------------------------------------------------------ AI providers
const PROVIDERS = {
  gemini: ["Gemini", "https://generativelanguage.googleapis.com/v1beta/models", "gemini", "https://aistudio.google.com/apikey", "gemini-2.5-flash"],
  openai: ["OpenAI", "https://api.openai.com/v1", "openai", "https://platform.openai.com/api-keys", "gpt-4o-mini"],
  xai: ["Grok", "https://api.x.ai/v1", "openai", "https://console.x.ai", "grok-4"],
  groq: ["Groq", "https://api.groq.com/openai/v1", "openai", "https://console.groq.com/keys", "llama-3.3-70b-versatile"],
  openrouter: ["OpenRouter", "https://openrouter.ai/api/v1", "openai", "https://openrouter.ai/keys", "google/gemini-2.5-flash"],
  anthropic: ["Claude", "https://api.anthropic.com/v1", "anthropic", "https://console.anthropic.com", ""],
  ollama: ["Ollama (on this machine)", "http://127.0.0.1:11434/v1", "openai", "https://ollama.com", "llama3.1"],
  custom: ["Custom (OpenAI-compatible)", "", "openai", "", ""],
};
const AI_ALIASES = { google: "gemini", grok: "xai", claude: "anthropic", local: "ollama" };
const AI_NO_KEY = new Set(["ollama", "custom"]);

let aiSaved = null; // { provider, models, base_url, key }
const aiProblem = { text: "", at: 0 };

function aiCurrent() {
  if (aiSaved && aiSaved.provider) {
    const p = AI_ALIASES[aiSaved.provider] || aiSaved.provider;
    return {
      provider: p,
      models: [...aiSaved.models],
      base_url: (aiSaved.base_url || "").replace(/\/+$/, ""),
      key: aiSaved.key ?? "",
    };
  }
  const rawP = env("PEAKCUT_AI_PROVIDER", "gemini").trim().toLowerCase();
  const p = AI_ALIASES[rawP] || rawP;
  const models = env("PEAKCUT_AI_MODELS", "")
    .split(",")
    .map((m) => m.trim())
    .filter(Boolean);
  return {
    provider: p,
    models,
    base_url: env("PEAKCUT_AI_BASE_URL", "").replace(/\/+$/, ""),
    key: readSecret("PEAKCUT_AI_KEY", "PEAKCUT_AI_KEY_FILE", 8),
  };
}
function aiBaseUrl() {
  const c = aiCurrent();
  return c.base_url || (PROVIDERS[c.provider]?.[1] ?? "");
}
function aiLabel() {
  return PROVIDERS[aiCurrent().provider]?.[0] ?? "";
}
function aiReady() {
  const c = aiCurrent();
  return Boolean(PROVIDERS[c.provider] && c.models.length && aiBaseUrl() && (c.key || AI_NO_KEY.has(c.provider)));
}
function aiPublic() {
  const c = aiCurrent();
  return {
    provider: c.provider,
    models: c.models,
    base_url: c.base_url,
    has_key: Boolean(c.key),
    key_hint: c.key.length >= 12 ? c.key.slice(-4) : "",
    ready: aiReady(),
    label: aiLabel(),
    saved_here: Boolean(aiSaved?.provider),
    providers: Object.entries(PROVIDERS).map(([id, v]) => ({
      id,
      label: v[0],
      address: v[1],
      needs_key: !AI_NO_KEY.has(id),
      key_url: v[3],
      example: v[4],
    })),
  };
}
function aiSave(providerId, modelIds, address = "", newKey = null) {
  const rawP = String(providerId || "").trim().toLowerCase();
  const p = AI_ALIASES[rawP] || rawP;
  if (!PROVIDERS[p]) throw new Error("Choose one of the AI services in the list.");
  const arr = Array.isArray(modelIds) ? modelIds : String(modelIds || "").split(",");
  const ms = arr
    .map((m) => String(m).trim().slice(0, 120))
    .filter(Boolean)
    .slice(0, 5);
  if (!ms.length) throw new Error("Enter the model to use.");
  if (ms.some((m) => !/^[\w.\-:/@]+$/.test(m))) {
    throw new Error("A model id has letters, digits and . - : / only.");
  }
  const base = String(address || "").trim().replace(/\/+$/, "").slice(0, 300);
  if (base && !/^https?:\/\/\S+$/.test(base)) {
    throw new Error("The address has to start with http:// or https://");
  }
  if (p === "custom" && !base) {
    throw new Error("A custom service needs its address, for example http://127.0.0.1:1234/v1");
  }
  const old = aiCurrent();
  const k = newKey === null && old.provider === p ? old.key : String(newKey || "").trim().slice(0, 400);
  if (!k && !AI_NO_KEY.has(p)) throw new Error("Paste the key for this service.");
  aiSaved = { provider: p, models: ms, base_url: base, key: k };
  aiProblem.text = "";
  aiProblem.at = 0;
  return aiPublic();
}
function aiExplain(err) {
  const text = String(err?.message || err || "");
  const low = text.toLowerCase();
  const name = aiCurrent().models[0] || "?";
  const status = (text.match(/^HTTP (\d{3})\b/) || [])[1] || "";
  if (["401", "403"].includes(status) || low.includes("api key") || low.includes("api_key") || low.includes("unauthorized")) {
    return `${aiLabel()} refused the key. Paste a working key under Settings, AI.`;
  }
  if (status === "404" && low.includes("model")) {
    return `${aiLabel()} doesn't know the model "${name}". Open Settings, AI, press Find models and pick one from the list.`;
  }
  if (text.includes("429") || low.includes("quota") || low.includes("rate limit")) {
    return `${aiLabel()} says the key has hit its limit or has no credit left.`;
  }
  if (low.includes("fetch failed") || low.includes("timeout") || low.includes("econnrefused")) {
    return `PeakCut couldn't reach ${aiLabel()}. Check the internet connection.`;
  }
  return "";
}
async function aiListModels(providerId, address, withKey) {
  const c = aiCurrent();
  const rawP = String(providerId || c.provider).toLowerCase();
  const p = AI_ALIASES[rawP] || rawP;
  if (!PROVIDERS[p]) throw new Error("Choose one of the AI services in the list.");
  const k = String(withKey || "").trim() || (c.provider === p ? c.key : "");
  const base = String(address || "").trim().replace(/\/+$/, "") || (c.provider === p ? c.base_url : "") || PROVIDERS[p][1];
  if (!base) throw new Error("Enter the service's address first.");
  const how = PROVIDERS[p][2];
  let resp;
  if (how === "gemini") {
    resp = await fetch(`${base}?pageSize=200`, { headers: { "x-goog-api-key": k }, signal: AbortSignal.timeout(20000) });
  } else if (how === "anthropic") {
    resp = await fetch(`${base}/models?limit=200`, {
      headers: { "x-api-key": k, "anthropic-version": "2023-06-01" },
      signal: AbortSignal.timeout(20000),
    });
  } else {
    resp = await fetch(`${base}/models`, {
      headers: k ? { Authorization: `Bearer ${k}` } : {},
      signal: AbortSignal.timeout(20000),
    });
  }
  if (!resp.ok) {
    const body = (await resp.text()).slice(0, 200).replace(k || "\0", "<key>");
    throw new Error(`HTTP ${resp.status} ${body}`);
  }
  const data = await resp.json();
  if (how === "gemini") {
    const out = [];
    for (const m of data.models || []) {
      if (!(m.supportedGenerationMethods || []).includes("generateContent")) continue;
      const mid = String(m.name || "").split("/").pop();
      const low = mid.toLowerCase();
      if (mid && low !== "aqa" && !["-tts", "-image", "imagen-", "veo-", "lyria-", "embedding"].some((t) => low.includes(t))) {
        out.push(mid);
      }
    }
    return [...new Set(out)].sort().slice(0, 400);
  }
  return [...new Set((data.data || []).map((m) => m?.id).filter(Boolean))].sort().slice(0, 400);
}
async function aiTest() {
  const c = aiCurrent();
  if (!aiReady()) throw new Error("Save a service, a model and a key first.");
  const model = c.models[0];
  const base = aiBaseUrl();
  const how = PROVIDERS[c.provider][2];
  const prompt = 'Answer with a JSON array that holds the single string "ok".';
  if (how === "gemini") {
    const mid = model.replace(/^models\//, "");
    const r = await fetch(`${base}/${mid}:generateContent`, {
      method: "POST",
      headers: { "Content-Type": "application/json", "x-goog-api-key": c.key },
      body: JSON.stringify({
        contents: [{ role: "user", parts: [{ text: prompt }] }],
        generationConfig: { temperature: 0.2, responseMimeType: "application/json" },
      }),
      signal: AbortSignal.timeout(30000),
    });
    if (!r.ok) throw new Error(`HTTP ${r.status} ${(await r.text()).slice(0, 200).replace(c.key || "\0", "<key>")}`);
    const d = await r.json();
    const text = (d.candidates?.[0]?.content?.parts || []).map((p) => p.text || "").join("");
    const u = d.usageMetadata || {};
    const tok = Number(u.totalTokenCount || 0);
    return { ok: true, model, tokens: tok, answer: text.slice(0, 80) };
  }
  if (how === "anthropic") {
    const r = await fetch(`${base}/messages`, {
      method: "POST",
      headers: { "Content-Type": "application/json", "x-api-key": c.key, "anthropic-version": "2023-06-01" },
      body: JSON.stringify({ model, max_tokens: 128, messages: [{ role: "user", content: prompt }] }),
      signal: AbortSignal.timeout(30000),
    });
    if (!r.ok) throw new Error(`HTTP ${r.status} ${(await r.text()).slice(0, 200).replace(c.key || "\0", "<key>")}`);
    const d = await r.json();
    const text = (d.content || []).filter((b) => b.type === "text").map((b) => b.text).join("");
    const u = d.usage || {};
    return { ok: true, model, tokens: Number(u.input_tokens || 0) + Number(u.output_tokens || 0), answer: text.slice(0, 80) };
  }
  const r = await fetch(`${base}/chat/completions`, {
    method: "POST",
    headers: {
      "Content-Type": "application/json",
      ...(c.key ? { Authorization: `Bearer ${c.key}` } : {}),
    },
    body: JSON.stringify({ model, messages: [{ role: "user", content: prompt }], stream: false }),
    signal: AbortSignal.timeout(30000),
  });
  if (!r.ok) throw new Error(`HTTP ${r.status} ${(await r.text()).slice(0, 200).replace(c.key || "\0", "<key>")}`);
  const d = await r.json();
  const text = d.choices?.[0]?.message?.content || "";
  const u = d.usage || {};
  return { ok: true, model, tokens: Number(u.prompt_tokens || 0) + Number(u.completion_tokens || 0), answer: String(text).slice(0, 80) };
}

function usageBrief(uid) {
  const now = nowSec();
  const midnight = new Date();
  midnight.setHours(0, 0, 0, 0);
  const midSec = midnight.getTime() / 1000;
  let calls = 0;
  let tokens = 0;
  for (const r of usageRecords) {
    if (r.user_id === uid && r.t >= midSec) {
      calls += 1;
      tokens += r.tokens_in + r.tokens_out;
    }
  }
  return {
    ready: aiReady(),
    provider: aiLabel(),
    model: aiCurrent().models[0] || "",
    today_calls: calls,
    today_tokens: tokens,
    problem: aiProblem.text && now - aiProblem.at < 6 * 3600 ? aiProblem.text : "",
  };
}

function recordUsage(uid, tokensIn, tokensOut, purpose, creator = null, place = "") {
  usageRecords.push({
    user_id: uid,
    t: nowSec(),
    tokens_in: Math.max(0, Math.floor(tokensIn)),
    tokens_out: Math.max(0, Math.floor(tokensOut)),
    purpose: String(purpose || "").slice(0, 60),
    creator,
    place: String(place || "").slice(0, 200),
  });
  bump(uid);
}

// ------------------------------------------------------------------ creators
const CREATOR_DEFAULTS = {
  name: "",
  channel: "",
  style: "bounce",
  layout: "blur",
  captions: true,
  min_len: 15,
  max_len: 60,
  max_clips: 6,
  min_score: 80,
  auto_watch: false,
  buffer_min: 20,
  live_per_hour: 4,
  ai_every_min: 3,
  ai_only_on_spike: true,
  auto_jump_pct: 60,
  plan: "free",
  decide_mode: "both",
  must_clip_min: 0,
  min_gap_min: 2,
  game: "",
  hook_text: "",
  description_text: "",
  trigger_words: "clip that, clip it",
  autopost: false,
  accounts: [],
  post_min_score: 75,
  post_gap_min: 45,
  daily_cap: 6,
  privacy: "public",
  post_footer: "",
  rate_per_1k: 0,
  channels: {},
};
const CREATOR_NUMERIC = {
  min_len: [5, 120],
  max_len: [10, 180],
  max_clips: [1, 20],
  min_score: [0, 100],
  buffer_min: [5, 120],
  live_per_hour: [1, 60],
  ai_every_min: [1, 30],
  auto_jump_pct: [20, 300],
  must_clip_min: [0, 240],
  min_gap_min: [0, 60],
  post_min_score: [0, 100],
  post_gap_min: [5, 1440],
  daily_cap: [1, 50],
};

function getCreatorsBucket(uid) {
  if (!creatorsMap.has(uid)) creatorsMap.set(uid, new Map());
  return creatorsMap.get(uid);
}
function fixCreator(c) {
  const ch = {};
  if (c.channels && typeof c.channels === "object") {
    for (const [k, v] of Object.entries(c.channels)) {
      if (CREATOR_PLATFORMS.includes(k) && v) ch[k] = String(v);
    }
  }
  if (c.channel) {
    const pk = platformKey(c.channel);
    if (pk && !Object.values(ch).includes(c.channel) && !ch[pk]) ch[pk] = c.channel;
  }
  c.channels = ch;
  if (!c.ai_every_min) c.ai_every_min = 3;
  if (!Object.values(ch).includes(c.channel)) {
    c.channel = CREATOR_PLATFORMS.map((k) => ch[k]).find(Boolean) || "";
  }
  return c;
}
function cleanCreatorData(data) {
  const out = {};
  for (const k of Object.keys(CREATOR_DEFAULTS)) {
    if (k === "captions") {
      if (k in data) {
        if (typeof data[k] !== "boolean") throw new Error("Captions must be on or off.");
        out[k] = data[k];
      }
      continue;
    }
    if (!(k in data) || data[k] === null || data[k] === undefined) continue;
    let v = data[k];
    if (k in CREATOR_NUMERIC) {
      const [lo, hi] = CREATOR_NUMERIC[k];
      v = Math.max(lo, Math.min(hi, Math.trunc(Number(v))));
    } else if (k === "auto_watch" || k === "autopost" || k === "ai_only_on_spike") {
      v = Boolean(v);
    } else if (k === "channels") {
      const next = {};
      if (v && typeof v === "object") {
        for (const [p, u] of Object.entries(v)) {
          if (CREATOR_PLATFORMS.includes(p) && String(u || "").trim()) {
            next[p] = String(u).trim().slice(0, 300);
          }
        }
      }
      v = next;
    } else if (k === "accounts") {
      v = Array.isArray(v) ? v.map(String).slice(0, 20) : [];
    } else if (k === "hook_text") {
      v = cleanHook(v);
    } else if (k === "description_text") {
      v = cleanDescription(v);
    } else if (k === "rate_per_1k") {
      v = Math.max(0, Math.min(1000, Number(v || 0)));
    } else if (k === "plan") {
      v = ["free", "pro", "max"].includes(v) ? v : "free";
    } else if (k === "decide_mode") {
      v = ["both", "either"].includes(v) ? v : "both";
    } else if (k === "privacy") {
      v = ["public", "unlisted", "private"].includes(v) ? v : "public";
    } else {
      v = String(v).trim().slice(0, 300);
    }
    out[k] = v;
  }
  return out;
}
function logCreator(uid, cid, msg) {
  const key = `${uid}:${cid}`;
  const list = creatorLogs.get(key) || [];
  list.unshift({ t: nowSec(), msg });
  if (list.length > 50) list.length = 50;
  creatorLogs.set(key, list);
  bump(uid);
}
function creatorRows(uid) {
  const bucket = getCreatorsBucket(uid);
  return [...bucket.values()].map((c) => ({
    ...c,
    live_job: null,
    log: (creatorLogs.get(`${uid}:${c.id}`) || []).slice(0, 30),
  }));
}

// ------------------------------------------------------------------ accounts & settings
const SETTING_DEFAULTS = {
  discord_webhook: "",
  telegram_token: "",
  telegram_chat: "",
  paused: false,
  digest_hour: 8,
  last_digest: "",
  tour_done: false,
};
function getSettings(uid) {
  if (!settingsMap.has(uid)) settingsMap.set(uid, { ...SETTING_DEFAULTS });
  return settingsMap.get(uid);
}
function publicSettings(uid) {
  const s = getSettings(uid);
  return {
    ...s,
    discord_webhook: s.discord_webhook ? "saved" : "",
    telegram_token: s.telegram_token ? "saved" : "",
    has_discord: Boolean(s.discord_webhook),
    has_telegram: Boolean(s.telegram_token),
  };
}
function getUserAccounts(uid) {
  if (!accountsMap.has(uid)) accountsMap.set(uid, new Map());
  return [...accountsMap.get(uid).values()];
}
const APP_CONFIG = {
  youtube: ["google", "Client ID", "Client secret", "GOOGLE_CLIENT_ID", "GOOGLE_CLIENT_SECRET"],
  instagram: ["instagram", "Instagram app ID", "Instagram app secret", "PEAKCUT_IG_APP_ID", "PEAKCUT_IG_APP_SECRET"],
  tiktok: ["tiktok", "Client key", "Client secret", "PEAKCUT_TIKTOK_CLIENT_KEY", "PEAKCUT_TIKTOK_CLIENT_SECRET"],
};
function appKeys(platform) {
  const cfg = APP_CONFIG[platform];
  if (!cfg) return ["", ""];
  const saved = appsSaved.get(cfg[0]);
  if (saved?.id && saved?.secret) return [saved.id, saved.secret];
  return [env(cfg[3], "").trim(), env(cfg[4], "").trim()];
}
function canConnect(platform) {
  const [id, secret] = appKeys(platform);
  return Boolean(id && secret);
}
function appsPublic() {
  const out = {};
  for (const [platform, cfg] of Object.entries(APP_CONFIG)) {
    const [cid, secret] = appKeys(platform);
    out[platform] = {
      ready: Boolean(cid && secret),
      id_label: cfg[1],
      secret_label: cfg[2],
      id_hint: cid.length > 10 ? cid.slice(0, 6) + "…" : cid,
      redirect: `${PUBLIC_URL}/oauth/${platform}/callback`,
      https: PUBLIC_URL.startsWith("https://"),
      from_dashboard: Boolean(appsSaved.get(cfg[0])?.id),
    };
  }
  return out;
}

// ------------------------------------------------------------------ jobs & ffmpeg clipping
const JOB_DEFAULTS = {
  max_clips: 6,
  min_len: 15,
  max_len: 60,
  style: "bounce",
  layout: "blur",
  quality: 720,
  range_start: null,
  range_end: null,
  captions: true,
  hook_text: "",
  description_text: "",
};
const JOB_LIMITS = {
  max_clips: [1, 20],
  min_len: [5, 120],
  max_len: [10, 180],
  quality: [360, 1080],
};

function cleanJobOptions(options) {
  const out = {};
  if (!options || typeof options !== "object") return out;
  for (const [k, raw] of Object.entries(options)) {
    if (k === "captions") {
      if (typeof raw !== "boolean") throw new Error("Captions must be on or off.");
      out[k] = raw;
      continue;
    }
    if (k === "hook_text" || k === "description_text") {
      out[k] = k === "hook_text" ? cleanHook(raw) : cleanDescription(raw);
      continue;
    }
    if (!(k in JOB_DEFAULTS) || raw === "" || raw === null || raw === undefined) continue;
    if (k in JOB_LIMITS) {
      const [lo, hi] = JOB_LIMITS[k];
      out[k] = Math.max(lo, Math.min(hi, Math.trunc(Number(raw))));
    } else if (k === "style") {
      out[k] = STYLES[raw] ? raw : JOB_DEFAULTS.style;
    } else if (k === "layout") {
      out[k] = LAYOUTS[raw] ? raw : JOB_DEFAULTS.layout;
    } else {
      const v = Number(raw);
      if (!Number.isFinite(v) || v < 0) throw new Error("That part of the video isn't valid.");
      out[k] = v;
    }
  }
  if (out.range_end !== undefined && out.range_end <= (out.range_start || 0)) {
    throw new Error("The end of the chosen part must be after its start.");
  }
  return out;
}

function getUserJobSet(uid) {
  if (!userJobs.has(uid)) userJobs.set(uid, new Set());
  return userJobs.get(uid);
}
function listUserJobs(uid) {
  const ids = getUserJobSet(uid);
  const out = [];
  for (const id of ids) {
    const j = jobsMap.get(id);
    if (j) out.push(j);
  }
  out.sort((a, b) => b.created - a.created);
  return out;
}
function getUserJob(uid, jid) {
  if (!/^[\w\-]{8,60}$/.test(String(jid || ""))) return null;
  const j = jobsMap.get(jid);
  return j && j.user === uid ? j : null;
}
function busyCount(uid) {
  return listUserJobs(uid).filter((j) => j.kind === "video" && (j.status === "queued" || j.status === "running")).length;
}
function publicJob(job) {
  const { dir, user, source_path, recover, ...rest } = job;
  const src = { ...(job.source || {}) };
  delete src.path;
  return {
    ...rest,
    source: src,
    clips: (job.clips || []).map(({ src: _s, fixed_words, fixed_for, ...c }) => c),
    ai: {
      tokens: job.ai?.tokens || 0,
      note: job.ai?.note || "",
      used: Boolean(job.ai?.model),
    },
  };
}
function newJobId() {
  const d = new Date();
  const pad = (n) => String(n).padStart(2, "0");
  const stamp = `${d.getUTCFullYear()}${pad(d.getUTCMonth() + 1)}${pad(d.getUTCDate())}-${pad(d.getUTCHours())}${pad(d.getUTCMinutes())}${pad(d.getUTCSeconds())}`;
  return `${stamp}-${crypto.randomBytes(5).toString("hex")}`;
}
function clipTitleName(clip, fallback) {
  const raw = String(clip?.title || clip?.hook || fallback || "clip");
  return (
    raw
      .toLowerCase()
      .replace(/[^a-z0-9]+/g, "-")
      .replace(/^-+|-+$/g, "")
      .slice(0, 60) || fallback || "clip"
  );
}

async function probeVideo(filePath) {
  const { stdout } = await execFileAsync("ffprobe", [
    "-v",
    "error",
    "-print_format",
    "json",
    "-show_format",
    "-show_streams",
    filePath,
  ]);
  const data = JSON.parse(stdout || "{}");
  const vStream = (data.streams || []).find((s) => s.codec_type === "video") || {};
  const aStream = (data.streams || []).find((s) => s.codec_type === "audio");
  const duration = Number(data.format?.duration || vStream.duration || 0);
  return {
    duration: Number.isFinite(duration) ? duration : 0,
    width: Number(vStream.width || 1280),
    height: Number(vStream.height || 720),
    hasAudio: Boolean(aStream),
  };
}

function escapeDrawtext(s) {
  return String(s || "")
    .replace(/\\/g, "\\\\")
    .replace(/:/g, "\\:")
    .replace(/'/g, "\u2019")
    .replace(/%/g, "\\%")
    .replace(/\r?\n/g, " ");
}

function buildFilter(layout, srcW, srcH, hookText, fontPath) {
  let eff = layout;
  if (srcH >= srcW && layout !== "crop") eff = "crop";
  if (!LAYOUTS[eff]) eff = "blur";
  let filter = "";
  if (eff === "crop") {
    filter = `[0:v]scale=${OUT_W}:${OUT_H}:force_original_aspect_ratio=increase,crop=${OUT_W}:${OUT_H},setsar=1[vout]`;
  } else if (eff === "left") {
    filter = `[0:v]scale=${OUT_W}:${OUT_H}:force_original_aspect_ratio=increase,crop=${OUT_W}:${OUT_H}:0:0,setsar=1[vout]`;
  } else if (eff === "right") {
    filter = `[0:v]scale=${OUT_W}:${OUT_H}:force_original_aspect_ratio=increase,crop=${OUT_W}:${OUT_H}:iw-${OUT_W}:0,setsar=1[vout]`;
  } else if (eff === "fit") {
    filter = `[0:v]scale=${OUT_W}:${OUT_H}:force_original_aspect_ratio=decrease,pad=${OUT_W}:${OUT_H}:(ow-iw)/2:(oh-ih)/2:black,setsar=1[vout]`;
  } else if (eff === "split") {
    filter =
      `[0:v]split=2[tl][tr];` +
      `[tl]crop=iw/2:ih:0:0,scale=${OUT_W}:${OUT_H / 2}:force_original_aspect_ratio=increase,crop=${OUT_W}:${OUT_H / 2}[top];` +
      `[tr]crop=iw/2:ih:iw/2:0,scale=${OUT_W}:${OUT_H / 2}:force_original_aspect_ratio=increase,crop=${OUT_W}:${OUT_H / 2}[bot];` +
      `[top][bot]vstack=inputs=2,setsar=1[vout]`;
  } else {
    const fgScale = eff === "zoom" ? `scale=${Math.round(OUT_W * 1.25)}:-2,crop=${OUT_W}:ih` : `scale=${OUT_W}:-2`;
    filter =
      `[0:v]split=2[bg][fg];` +
      `[bg]scale=${OUT_W}:${OUT_H}:force_original_aspect_ratio=increase,crop=${OUT_W}:${OUT_H},boxblur=20:8[b];` +
      `[fg]${fgScale}[f];` +
      `[b][f]overlay=(W-w)/2:(H-h)/2,setsar=1[vout]`;
  }
  if (hookText && fs.existsSync(fontPath)) {
    const safe = escapeDrawtext(hookText).slice(0, 48);
    filter =
      filter.replace(/\[vout\]$/, "[pre];") +
      `[pre]drawtext=fontfile='${fontPath}':text='${safe}':fontcolor=0x14100E:fontsize=46:box=1:boxcolor=white@0.95:boxborderw=18:x=(w-text_w)/2:y=240[vout]`;
  }
  return filter;
}

async function renderClipFile(job, clip) {
  const srcPath = job.source_path;
  const clipsDir = path.join(job.dir, "clips");
  fs.mkdirSync(clipsDir, { recursive: true });
  const outMp4 = path.join(clipsDir, clip.file);
  const outJpg = path.join(clipsDir, clip.cover);
  const dur = Math.max(1, clip.end - clip.start);
  const fontFile = clip.style === "hype" ? "Anton-Regular.ttf" : "Poppins-ExtraBold.ttf";
  const fontPath = path.join(FONTS_DIR, fontFile);
  const filter = buildFilter(clip.layout || "blur", job.width || 1280, job.height || 720, clip.hook || "", fontPath);

  const args = [
    "-y",
    "-ss",
    String(Math.max(0, clip.start)),
    "-i",
    srcPath,
    "-t",
    String(dur),
    "-filter_complex",
    filter,
    "-map",
    "[vout]",
    ...(job.hasAudio ? ["-map", "0:a?", "-c:a", "aac", "-b:a", "128k"] : []),
    "-c:v",
    "libx264",
    "-preset",
    "ultrafast",
    "-crf",
    "26",
    "-r",
    String(OUT_FPS),
    "-pix_fmt",
    "yuv420p",
    "-movflags",
    "+faststart",
    outMp4,
  ];
  await execFileAsync("ffmpeg", args, { timeout: 180000, maxBuffer: 10 * 1024 * 1024 });

  // Cover frame
  await execFileAsync(
    "ffmpeg",
    ["-y", "-ss", String(Math.max(0, clip.start + Math.min(1, dur / 2))), "-i", srcPath, "-frames:v", "1", "-vf", `scale=540:-2`, outJpg],
    { timeout: 30000 }
  ).catch(() => {});
}

async function processUploadedJob(job) {
  const uid = job.user;
  try {
    queueEpoch += 1;
    job.status = "running";
    job.stage = "Inspecting video…";
    job.progress = 0.1;
    bump(uid);

    const info = await probeVideo(job.source_path);
    job.duration = info.duration;
    job.width = info.width;
    job.height = info.height;
    job.hasAudio = info.hasAudio;

    const clipsDir = path.join(job.dir, "clips");
    fs.mkdirSync(clipsDir, { recursive: true });
    const thumbPath = path.join(clipsDir, "thumb.jpg");
    await execFileAsync(
      "ffmpeg",
      ["-y", "-ss", String(Math.min(1, info.duration / 3)), "-i", job.source_path, "-frames:v", "1", "-vf", "scale=480:-2", thumbPath],
      { timeout: 30000 }
    )
      .then(() => {
        job.thumb = true;
      })
      .catch(() => {});

    const opts = { ...JOB_DEFAULTS, ...(job.options || {}) };
    const startAt = Number(opts.range_start || 0);
    const endAt = opts.range_end ? Math.min(info.duration, Number(opts.range_end)) : info.duration;
    const span = Math.max(0, endAt - startAt);
    if (span <= 0) throw new Error("Could not read a valid video duration.");

    const minLen = Number(opts.min_len || 15);
    const maxLen = Math.max(minLen, Number(opts.max_len || 60));
    const maxClips = Number(opts.max_clips || 6);
    const segLen = Math.max(1, Math.min(maxLen, span < minLen ? span : Math.max(minLen, Math.min(30, span / Math.max(1, Math.min(maxClips, 3))))));
    const count = Math.max(1, Math.min(maxClips, Math.floor(span / segLen) || 1));

    const baseTitle = path.basename(job.source.name, path.extname(job.source.name)).replace(/[_\-]+/g, " ").trim() || "Clip";
    job.title = job.title || baseTitle;
    job.clips = [];

    for (let i = 0; i < count; i++) {
      const s = startAt + i * segLen;
      const e = i === count - 1 ? Math.min(endAt, s + maxLen) : Math.min(endAt, s + segLen);
      if (e - s < 0.8) continue;
      const cid = `clip${String(i + 1).padStart(2, "0")}`;
      job.clips.push({
        id: cid,
        index: i + 1,
        start: Number(s.toFixed(2)),
        end: Number(e.toFixed(2)),
        score: Math.max(72, 92 - i * 4),
        hook: opts.hook_text || `${baseTitle} — Part ${i + 1}`.slice(0, 60),
        title: `${baseTitle} #${i + 1}`,
        description: opts.description_text || "",
        style: opts.style || "bounce",
        layout: opts.layout || "blur",
        captions: Boolean(opts.captions),
        status: "queued",
        version: 1,
        file: `${cid}.mp4`,
        cover: `${cid}.jpg`,
        made_at: nowSec(),
        posts: {},
      });
    }

    const started = nowSec();
    for (let i = 0; i < job.clips.length; i++) {
      const clip = job.clips[i];
      clip.status = "rendering";
      job.stage = `Rendering clip ${i + 1} of ${job.clips.length}…`;
      job.progress = 0.2 + 0.75 * (i / job.clips.length);
      bump(uid);
      try {
        await renderClipFile(job, clip);
        clip.status = "done";
        clip.made_at = nowSec();
      } catch (err) {
        clip.status = "error";
        clip.error = String(err?.message || "Render failed").slice(0, 240);
      }
      bump(uid);
    }

    job.took = Math.max(1, Math.round(nowSec() - started));
    job.progress = 1;
    job.status = "done";
    job.stage = job.clips.length ? `Ready (${job.clips.length} clip${job.clips.length === 1 ? "" : "s"})` : "No clips found";
    job.ai = {
      tokens: 0,
      model: "",
      note: aiReady()
        ? "Segmented evenly with ffmpeg (local speech-to-text requires the Python sherpa-onnx worker)."
        : "Segmented evenly with ffmpeg. Connect an AI key in Settings -> AI anytime.",
    };
    bump(uid);
    if (job.creator) logCreator(uid, job.creator, `Finished ${job.clips.length} clip(s) from ${job.title}`);
  } catch (err) {
    job.status = "error";
    job.error = String(err?.message || "Could not process this video.").slice(0, 300);
    job.stage = "Failed";
    bump(uid);
  } finally {
    queueEpoch += 1;
  }
}

function createJob(uid, source, options, creator = null, kind = "video") {
  const jid = newJobId();
  const dir = path.join(userDir(uid), "jobs", jid);
  fs.mkdirSync(path.join(dir, "clips"), { recursive: true });
  const job = {
    id: jid,
    user: uid,
    kind,
    creator: creator || null,
    dir,
    source: { ...source },
    source_path: source.path || "",
    options: { ...JOB_DEFAULTS, ...cleanJobOptions(options) },
    title: source.name || source.url || "Video",
    uploader: "",
    duration: 0,
    thumb: false,
    status: "queued",
    stage: "Queued",
    progress: 0,
    error: null,
    created: nowSec(),
    took: 0,
    clips: [],
    ai: { tokens: 0, note: "", model: "" },
  };
  jobsMap.set(jid, job);
  getUserJobSet(uid).add(jid);
  bump(uid);
  return job;
}

function deleteJobFiles(uid, jid) {
  const j = getUserJob(uid, jid);
  if (!j) return false;
  try {
    fs.rmSync(j.dir, { recursive: true, force: true });
  } catch {}
  jobsMap.delete(jid);
  getUserJobSet(uid).delete(jid);
  bump(uid);
  return true;
}

// ------------------------------------------------------------------ storage info
function getFolderSize(folder) {
  let total = 0;
  try {
    for (const entry of fs.readdirSync(folder, { withFileTypes: true })) {
      const full = path.join(folder, entry.name);
      if (entry.isDirectory()) total += getFolderSize(full);
      else if (entry.isFile()) total += fs.statSync(full).size;
    }
  } catch {}
  return total;
}
function diskInfo(local = false) {
  let freeGb = 10;
  let totalGb = 50;
  try {
    const s = fs.statfsSync(DATA_DIR);
    freeGb = (s.bavail * s.bsize) / 1e9;
    totalGb = (s.blocks * s.bsize) / 1e9;
  } catch {}
  const usedGb = getFolderSize(DATA_DIR) / 1e9;
  return {
    path: DATA_DIR,
    drive: path.parse(DATA_DIR).root || "/",
    free_gb: Number(freeGb.toFixed(1)),
    total_gb: Number(totalGb.toFixed(1)),
    used_gb: Number(usedGb.toFixed(2)),
    min_free_gb: MIN_FREE_DISK_GB,
    full: freeGb < MIN_FREE_DISK_GB,
    fixed: Boolean(env("PEAKCUT_DATA")),
    pending: storagePending,
    local: Boolean(local),
  };
}

// ------------------------------------------------------------------ Express app
const app = express();
app.disable("x-powered-by");
if (env("PEAKCUT_TRUST_PROXY", "1") !== "0") app.set("trust proxy", true);

app.use(cookieParser());
app.use(
  compression({
    threshold: 800,
    filter: (req, res) => {
      if (req.path.startsWith("/media/") || req.path.startsWith("/api/upload") || /\.(mp4|jpg|png|webp|ico)$/i.test(req.path)) {
        return false;
      }
      return compression.filter(req, res);
    },
  })
);

// JSON parser for non-chunked, non-multipart routes (256 KB cap matching original Gate)
app.use((req, res, next) => {
  if (req.method === "PUT" && req.path.startsWith("/api/upload/")) return next();
  if (req.path === "/api/upload") return next();
  express.json({ limit: "256kb" })(req, res, (err) => {
    if (err) return res.status(err.status || 400).json({ detail: "That request is too large or invalid." });
    next();
  });
});

// Security headers (iframe-friendly for AI Studio preview: NO X-Frame-Options: DENY, NO frame-ancestors 'none')
const CSP =
  "default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline' https://fonts.googleapis.com; " +
  "font-src 'self' https://fonts.gstatic.com; img-src 'self' https: data:; media-src 'self' blob:; connect-src 'self'; " +
  "frame-src https://player.twitch.tv https://www.youtube-nocookie.com https://player.kick.com; base-uri 'self'; " +
  "form-action 'self' https://accounts.google.com";

const OPEN_PREFIXES = ["/api/auth/", "/pub/", "/api/public", "/auth/google/", "/auth/verify", "/brand/", "/assets/", "/healthz", "/favicon.ico", "/robots.txt", "/sitemap.xml"];
const OPEN_PAGES = new Set(["/", "/login", "/signup", "/reset", "/privacy", "/terms", "/acceptable-use"]);

app.use((req, res, next) => {
  res.setHeader("X-Content-Type-Options", "nosniff");
  res.setHeader("Referrer-Policy", "strict-origin-when-cross-origin");
  res.setHeader("Content-Security-Policy", CSP);
  if (req.path.startsWith("/api/")) res.setHeader("Cache-Control", "no-store");

  const isOpen = OPEN_PAGES.has(req.path) || OPEN_PREFIXES.some((p) => req.path.startsWith(p));
  const adminArea = req.path === "/admin" || req.path.startsWith("/admin/") || req.path.startsWith("/api/admin/");

  let user = null;
  if (ACCOUNTS) {
    const token = req.cookies?.[COOKIE] || "";
    if (token) {
      const s = sessions.get(sha256(token));
      if (s && nowSec() - s.createdAt < SESSION_DAYS * 86400) {
        const u = users.get(s.userId);
        if (u && !u.disabled) user = u;
      }
    }
  } else {
    if (req.path === "/" || req.path === "/reset" || req.path.startsWith("/auth/")) {
      return res.redirect(303, "/app");
    }
    if (req.path.startsWith("/api/auth/") && req.path !== "/api/auth/me") {
      return res.status(404).json({ detail: "Not Found" });
    }
    user = LOCAL_USER;
  }

  if (adminArea && (!user || !user.is_admin || user.disabled)) {
    return res.status(404).json({ detail: "Not Found" });
  }
  if (!user && !isOpen) {
    if (req.path === "/app" || req.path.startsWith("/app/")) return res.redirect(303, "/login");
    return res.status(401).json({ detail: "Please sign in." });
  }
  if (user && (req.path === "/login" || req.path === "/signup")) {
    return res.redirect(303, "/app");
  }
  if (user) user.last_seen = nowSec();
  req.user = user;
  next();
});

const requireAdmin = (req, res) => {
  if (!req.user || !req.user.is_admin || req.user.disabled) {
    res.status(404).json({ detail: "Not Found" });
    return false;
  }
  return true;
};

// ------------------------------------------------------------------ pages & assets
function escapeHtml(s) {
  return String(s || "")
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
}
function getSiteUrl(req) {
  if (env("PEAKCUT_PUBLIC_URL")) return PUBLIC_URL;
  const proto = req.get("x-forwarded-proto") || req.protocol || "http";
  const host = req.get("host") || `127.0.0.1:${PORT}`;
  return `${proto}://${host}`;
}

app.get("/", (req, res) => {
  const html = fs.readFileSync(path.join(WEB, "landing.html"), "utf8").replaceAll("{{SITE}}", getSiteUrl(req));
  res.setHeader("Cache-Control", "public, max-age=300");
  res.type("html").send(html);
});

app.get("/robots.txt", (req, res) => {
  res
    .type("text/plain")
    .send(
      `User-agent: *\nAllow: /\nDisallow: /app\nDisallow: /api/\nDisallow: /auth/\nDisallow: /reset\nDisallow: /media/\n\nSitemap: ${getSiteUrl(req)}/sitemap.xml\n`
    );
});

app.get("/sitemap.xml", (req, res) => {
  const site = getSiteUrl(req);
  const day = dayKey();
  const pages = [
    ["/", "1.0", "weekly"],
    ["/signup", "0.8", "monthly"],
    ["/login", "0.4", "monthly"],
    ["/terms", "0.3", "yearly"],
    ["/privacy", "0.3", "yearly"],
    ["/acceptable-use", "0.2", "yearly"],
  ];
  const body = pages
    .map(([u, p, c]) => `<url><loc>${site}${u}</loc><lastmod>${day}</lastmod><changefreq>${c}</changefreq><priority>${p}</priority></url>`)
    .join("");
  res.type("application/xml").send(`<?xml version="1.0" encoding="UTF-8"?><urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">${body}</urlset>`);
});

app.get(["/login", "/signup"], (_req, res) => res.sendFile(path.join(WEB, "auth.html")));
app.get("/reset", (_req, res) => res.sendFile(path.join(WEB, "reset.html")));

const LEGAL = {
  privacy: ["Privacy Policy", "How PeakCut collects, uses and protects your data."],
  terms: ["Terms of Service", "The terms for using PeakCut."],
  "acceptable-use": ["Acceptable Use Policy", "What you may and may not do with PeakCut."],
};
app.get(["/privacy", "/terms", "/acceptable-use"], (req, res) => {
  const page = req.path.replace(/^\//, "");
  const [title, desc] = LEGAL[page];
  const who = CONTACT_EMAIL
    ? `<a href="mailto:${escapeHtml(CONTACT_EMAIL)}">${escapeHtml(CONTACT_EMAIL)}</a>`
    : "the contact details on our website";
  const name = escapeHtml(LEGAL_NAME || "PeakCut");
  const law = LEGAL_COUNTRY
    ? `the laws of ${escapeHtml(LEGAL_COUNTRY)}`
    : "the laws of the country where PeakCut's operator is established";
  let out = fs.readFileSync(path.join(WEB, "legal.html"), "utf8");
  const map = {
    "{{CONTACT}}": who,
    "{{PAGE}}": page,
    "{{PAGE_PATH}}": page,
    "{{SITE}}": escapeHtml(getSiteUrl(req)),
    "{{NAME}}": name,
    "{{LAW}}": law,
    "{{TITLE}}": title,
    "{{DESC}}": desc,
  };
  for (const [k, v] of Object.entries(map)) out = out.replaceAll(k, v);
  res.type("html").send(out);
});

app.get(["/app", "/app/{*splat}"], (_req, res) => res.sendFile(path.join(WEB, "index.html")));
app.get(["/admin", "/admin/{*splat}"], (req, res) => {
  if (!requireAdmin(req, res)) return;
  res.sendFile(path.join(WEB, "admin.html"));
});

app.get("/healthz", (_req, res) => res.json({ ok: true }));

app.get("/brand/:name", (req, res) => {
  const name = req.params.name;
  if (!/^[\w\-]+\.(svg|png|ico|webp|jpg|mp4)$/.test(name)) return res.status(404).end();
  const fp = path.join(WEB, "brand", name);
  if (!fs.existsSync(fp)) return res.status(404).end();
  res.setHeader("Cache-Control", "public, max-age=604800");
  res.sendFile(fp);
});

app.get("/assets/:name", (req, res) => {
  const name = req.params.name;
  if (!/^[\w\-]+\.js$/.test(name)) return res.status(404).end();
  const fp = path.join(WEB, name);
  if (!fs.existsSync(fp)) return res.status(404).end();
  res.setHeader("Cache-Control", "public, max-age=86400");
  res.type("text/javascript").sendFile(fp);
});

app.get("/favicon.ico", (_req, res) => res.redirect(308, "/brand/favicon.svg"));

// ------------------------------------------------------------------ auth routes
function startSession(res, user) {
  const token = crypto.randomBytes(32).toString("base64url");
  sessions.set(sha256(token), { userId: user.id, createdAt: nowSec() });
  res.cookie(COOKIE, token, {
    httpOnly: true,
    sameSite: "lax",
    secure: HTTPS,
    maxAge: SESSION_DAYS * 86400 * 1000,
    path: "/",
  });
}

app.get("/api/public", (_req, res) => {
  res.json({ google: false, mail: false, verify_email: VERIFY_EMAIL });
});

app.get("/api/auth/me", (req, res) => {
  res.json({ user: req.user ? publicUser(req.user) : null });
});

app.post("/api/auth/signup", (req, res) => {
  try {
    throttle(`signup:${req.ip}`, 8, 3600);
    const email = String(req.body?.email || "").trim().toLowerCase();
    const password = String(req.body?.password || "");
    const name = String(req.body?.name || "").trim().slice(0, 80);
    if (!/^[^@\s]+@[^@\s]+\.[A-Za-z]{2,24}$/.test(email)) return res.status(400).json({ detail: "Enter a valid email address." });
    if (password.length < 8) return res.status(400).json({ detail: "Use a password of at least 8 characters." });
    if (usersByEmail.has(email)) return res.status(400).json({ detail: "An account with this email already exists." });
    const uid = `u_${crypto.randomBytes(8).toString("hex")}`;
    const user = {
      id: uid,
      email,
      name: name || email.split("@")[0],
      password_hash: hashPassword(password),
      google_sub: "",
      is_admin: users.size <= 1,
      disabled: false,
      verified: true,
      created_at: nowSec(),
      last_seen: nowSec(),
      photo: 0,
    };
    users.set(uid, user);
    usersByEmail.set(email, uid);
    startSession(res, user);
    res.json({ user: publicUser(user) });
  } catch (err) {
    res.status(err.status || 400).json({ detail: err.message });
  }
});

app.post("/api/auth/login", (req, res) => {
  try {
    const email = String(req.body?.email || "").trim().toLowerCase();
    const password = String(req.body?.password || "");
    throttle(`login:${req.ip}`, 30, 600);
    const uid = usersByEmail.get(email);
    const u = uid ? users.get(uid) : null;
    if (!u || !u.password_hash || !verifyPassword(password, u.password_hash)) {
      return res.status(400).json({ detail: "Wrong email or password." });
    }
    if (u.disabled) return res.status(400).json({ detail: "This account is disabled." });
    startSession(res, u);
    res.json({ user: publicUser(u) });
  } catch (err) {
    res.status(err.status || 400).json({ detail: err.message });
  }
});

app.post("/api/auth/logout", (req, res) => {
  const token = req.cookies?.[COOKIE];
  if (token) sessions.delete(sha256(token));
  res.clearCookie(COOKIE, { path: "/" });
  res.json({ ok: true });
});

app.post("/api/auth/password", (req, res) => {
  if (!req.user) return res.status(401).json({ detail: "Please sign in." });
  const cur = String(req.body?.current || "");
  const nextPw = String(req.body?.new || "");
  if (nextPw.length < 8) return res.status(400).json({ detail: "Use a password of at least 8 characters." });
  if (req.user.password_hash && !verifyPassword(cur, req.user.password_hash)) {
    return res.status(400).json({ detail: "Your current password is wrong." });
  }
  req.user.password_hash = hashPassword(nextPw);
  res.json({ ok: true });
});

app.post("/api/auth/forgot", (_req, res) => res.json({ ok: true }));
app.post("/api/auth/reset", (_req, res) => res.status(501).json({ detail: "Password reset via email is not configured." }));
app.post("/api/auth/resend-verification", (_req, res) => res.json({ verified: true, sent: false, mail_ready: false }));
app.get("/auth/verify", (_req, res) => res.redirect(303, "/app?verified=1"));
app.get("/auth/google/start", (_req, res) => res.status(404).end());
app.get("/auth/google/callback", (_req, res) => res.redirect(303, "/login?error=google"));

// ------------------------------------------------------------------ status & sync
app.get("/api/status", (req, res) => {
  const uid = req.user.id;
  const notifs = notificationsMap.get(uid) || [];
  res.json({
    user: publicUser(req.user),
    update: null,
    accounts: ACCOUNTS,
    disk_full: diskInfo(false).full,
    no_ffmpeg: NO_FFMPEG,
    links: { repo: REPO_URL, follow: FOLLOW_URL },
    ai: usageBrief(uid),
    unread: notifs.filter((n) => !n.read).length,
    tour: !getSettings(uid).tour_done,
    youtube: canConnect("youtube"),
    connect: {
      youtube: canConnect("youtube"),
      instagram: canConnect("instagram"),
      tiktok: canConnect("tiktok"),
    },
    max_upload_mb: MAX_UPLOAD_MB,
    upload_part_mb: UPLOAD_PART_MB,
    max_batch: MAX_ACTIVE_JOBS_PER_USER,
    styles: Object.fromEntries(Object.entries(STYLES).map(([k, v]) => [k, v.label])),
    layouts: LAYOUTS,
  });
});

function syncToken(uid) {
  return `${BOOT}.${userVersion(uid)}.${busyCount(uid) ? queueEpoch : 0}`;
}

app.get("/api/sync", (req, res) => {
  const uid = req.user.id;
  const token = syncToken(uid);
  if (req.query.v && req.query.v === token) {
    return res.json({ v: token });
  }
  const notifs = notificationsMap.get(uid) || [];
  res.json({
    v: token,
    jobs: listUserJobs(uid).map(publicJob),
    creators: creatorRows(uid),
    accounts: getUserAccounts(uid),
    ai: usageBrief(uid),
    unread: notifs.filter((n) => !n.read).length,
  });
});

// ------------------------------------------------------------------ jobs & previews
app.get("/api/jobs", (req, res) => {
  res.json(listUserJobs(req.user.id).map(publicJob));
});

app.get("/api/jobs/:jid", (req, res) => {
  const j = getUserJob(req.user.id, req.params.jid);
  if (!j) return res.status(404).json({ detail: "No such video" });
  res.json(publicJob(j));
});

app.get("/api/preview", async (req, res) => {
  const url = String(req.query.url || "").trim().slice(0, 500);
  if (!siteAllowed(url)) {
    return res.status(400).json({ detail: "Paste a full link to a YouTube, Twitch or Kick video." });
  }
  try {
    const pk = platformKey(url);
    if (pk === "youtube") {
      const r = await fetch(`https://www.youtube.com/oembed?url=${encodeURIComponent(url)}&format=json`, {
        signal: AbortSignal.timeout(8000),
      });
      if (r.ok) {
        const d = await r.json();
        return res.json({
          title: d.title || url,
          uploader: d.author_name || "YouTube",
          duration: 0,
          thumbnail: d.thumbnail_url || "",
          url,
        });
      }
    }
    res.json({ title: url, uploader: pk ? pk[0].toUpperCase() + pk.slice(1) : "", duration: 0, thumbnail: "", url });
  } catch {
    res.status(422).json({ detail: "Couldn't open that video. Check the link is public and complete." });
  }
});

app.post("/api/jobs", (req, res) => {
  const url = String(req.body?.url || "").trim().slice(0, 500);
  if (!siteAllowed(url)) {
    return res.status(400).json({ detail: "Paste a full link to a YouTube, Twitch or Kick video." });
  }
  if (!HAS_YTDLP) {
    return res.status(501).json({
      detail: "Direct YouTube/Twitch/Kick link downloading requires yt-dlp, which is not available in this Node.js runtime. Upload a video file instead.",
    });
  }
  const uid = req.user.id;
  if (busyCount(uid) >= MAX_ACTIVE_JOBS_PER_USER) {
    return res.status(429).json({ detail: `You already have ${MAX_ACTIVE_JOBS_PER_USER} videos in progress.` });
  }
  try {
    const creator = req.body?.creator ? String(req.body.creator) : null;
    if (creator && !getCreatorsBucket(uid).has(creator)) return res.status(404).json({ detail: "No such creator" });
    const job = createJob(uid, { type: "url", url, name: url }, req.body?.options || {}, creator);
    job.status = "error";
    job.stage = "Unavailable";
    job.error = "Direct link downloads are not yet migrated. Please upload a video file.";
    bump(uid);
    res.json(publicJob(job));
  } catch (err) {
    res.status(400).json({ detail: err.message });
  }
});

// ------------------------------------------------------------------ file uploads (single & chunked)
const upload = multer({
  dest: UPLOADS_DIR,
  limits: { fileSize: (MAX_UPLOAD_MB + 8) * 1024 * 1024 },
});

app.post("/api/upload", upload.single("file"), (req, res) => {
  const file = req.file;
  if (!file) return res.status(400).json({ detail: "Choose a video file to upload." });
  const cleanup = () => fs.rmSync(file.path, { force: true });
  try {
    if (NO_FFMPEG) {
      cleanup();
      return res.status(503).json({ detail: FFMPEG_HELP });
    }
    const uid = req.user.id;
    if (busyCount(uid) >= MAX_ACTIVE_JOBS_PER_USER) {
      cleanup();
      return res.status(429).json({ detail: `You already have ${MAX_ACTIVE_JOBS_PER_USER} videos in progress.` });
    }
    const rawName = path.basename(file.originalname || "video.mp4").replace(/[^\w.\- ]/g, "_").slice(0, 120);
    const ext = path.extname(rawName).toLowerCase();
    if (!VIDEO_TYPES.has(ext)) {
      cleanup();
      return res.status(400).json({ detail: "Upload a video file (mp4, mov, mkv or webm)." });
    }
    const creator = String(req.body?.creator || "").trim() || null;
    if (creator && !getCreatorsBucket(uid).has(creator)) {
      cleanup();
      return res.status(404).json({ detail: "No such creator" });
    }
    let opts = {};
    try {
      const parsed = JSON.parse(String(req.body?.options || "{}"));
      if (parsed && typeof parsed === "object") opts = parsed;
    } catch {}

    const job = createJob(uid, { type: "file", path: "", name: rawName }, opts, creator);
    const dest = path.join(job.dir, `source${ext}`);
    fs.renameSync(file.path, dest);
    job.source.path = dest;
    job.source_path = dest;
    bump(uid);
    setImmediate(() => processUploadedJob(job));
    res.json(publicJob(job));
  } catch (err) {
    cleanup();
    res.status(400).json({ detail: err.message });
  }
});

app.post("/api/upload/start", (req, res) => {
  if (NO_FFMPEG) return res.status(503).json({ detail: FFMPEG_HELP });
  const uid = req.user.id;
  if (busyCount(uid) >= MAX_ACTIVE_JOBS_PER_USER) {
    return res.status(429).json({ detail: `You already have ${MAX_ACTIVE_JOBS_PER_USER} videos in progress.` });
  }
  const rawName = path.basename(String(req.body?.name || "video.mp4")).replace(/[^\w.\- ]/g, "_").slice(0, 120);
  const ext = path.extname(rawName).toLowerCase();
  if (!VIDEO_TYPES.has(ext)) return res.status(400).json({ detail: "Upload a video file (mp4, mov, mkv or webm)." });
  const size = req.body?.size;
  if (typeof size !== "number" || !Number.isInteger(size) || size <= 0) {
    return res.status(400).json({ detail: "Bad file size." });
  }
  if (size > MAX_UPLOAD_MB * 1024 * 1024) {
    return res.status(413).json({ detail: `That file is too big. The limit is ${MAX_UPLOAD_MB} MB.` });
  }
  const creator = String(req.body?.creator || "").trim();
  if (creator && !getCreatorsBucket(uid).has(creator)) return res.status(404).json({ detail: "No such creator" });
  const opts = req.body?.options && typeof req.body.options === "object" ? req.body.options : {};
  try {
    cleanJobOptions(opts);
  } catch (err) {
    return res.status(400).json({ detail: err.message });
  }
  const part = UPLOAD_PART_MB * 1024 * 1024;
  const parts = Math.ceil(size / part);
  const upid = crypto.randomBytes(12).toString("hex");
  const dir = path.join(UPLOADS_DIR, `up-${upid}`);
  fs.mkdirSync(dir, { recursive: true });
  const meta = { id: upid, user: uid, name: rawName, ext, size, part, parts, options: opts, creator, dir, t: nowSec() };
  uploadsMap.set(upid, meta);
  res.json({ id: upid, part, parts });
});

app.put("/api/upload/:upid/:n", (req, res) => {
  const upid = req.params.upid;
  const n = Number(req.params.n);
  const meta = uploadsMap.get(upid);
  if (!meta || meta.user !== req.user.id) return res.status(404).json({ detail: "No such upload" });
  if (!Number.isInteger(n) || n < 0 || n >= meta.parts) return res.status(400).json({ detail: "No such piece." });
  const want = n < meta.parts - 1 ? meta.part : meta.size - meta.part * (meta.parts - 1);
  const outPath = path.join(meta.dir, `${String(n).padStart(5, "0")}.part`);
  const tmpPath = `${outPath}.${crypto.randomBytes(4).toString("hex")}.tmp`;
  const ws = fs.createWriteStream(tmpPath);
  let got = 0;
  let aborted = false;
  req.on("data", (chunk) => {
    got += chunk.length;
    if (got > want) {
      aborted = true;
      ws.destroy();
      fs.rmSync(tmpPath, { force: true });
      if (!res.headersSent) res.status(400).json({ detail: "That piece is the wrong size." });
    }
  });
  req.pipe(ws);
  ws.on("finish", () => {
    if (aborted) return;
    if (got !== want) {
      fs.rmSync(tmpPath, { force: true });
      return res.status(400).json({ detail: "That piece is the wrong size." });
    }
    fs.renameSync(tmpPath, outPath);
    res.json({ ok: true, n });
  });
  ws.on("error", () => {
    fs.rmSync(tmpPath, { force: true });
    if (!res.headersSent) res.status(500).json({ detail: "Failed to save upload piece." });
  });
});

app.post("/api/upload/:upid/finish", async (req, res) => {
  const upid = req.params.upid;
  const meta = uploadsMap.get(upid);
  if (!meta || meta.user !== req.user.id) return res.status(404).json({ detail: "This upload has expired. Start it again." });
  const parts = [];
  for (let i = 0; i < meta.parts; i++) {
    const p = path.join(meta.dir, `${String(i).padStart(5, "0")}.part`);
    if (!fs.existsSync(p)) return res.status(409).json({ detail: `Piece ${i + 1} of ${meta.parts} has not arrived yet.` });
    parts.push(p);
  }
  const job = createJob(req.user.id, { type: "file", path: "", name: meta.name }, meta.options, meta.creator || null);
  const dest = path.join(job.dir, `source${meta.ext}`);
  try {
    const out = fs.createWriteStream(dest);
    for (const p of parts) {
      await new Promise((resolve, reject) => {
        const rs = fs.createReadStream(p);
        rs.on("error", reject);
        rs.on("end", resolve);
        rs.pipe(out, { end: false });
      });
    }
    await new Promise((resolve) => out.end(resolve));
  } catch (err) {
    deleteJobFiles(req.user.id, job.id);
    return res.status(507).json({ detail: "Could not save this video file." });
  }
  fs.rmSync(meta.dir, { recursive: true, force: true });
  uploadsMap.delete(upid);
  job.source.path = dest;
  job.source_path = dest;
  bump(req.user.id);
  setImmediate(() => processUploadedJob(job));
  res.json(publicJob(job));
});

app.delete("/api/upload/:upid", (req, res) => {
  const meta = uploadsMap.get(req.params.upid);
  if (!meta || meta.user !== req.user.id) return res.status(404).json({ detail: "No such upload" });
  fs.rmSync(meta.dir, { recursive: true, force: true });
  uploadsMap.delete(req.params.upid);
  res.json({ ok: true });
});

app.post("/api/jobs/:jid/clips/:cid/render", async (req, res) => {
  const job = getUserJob(req.user.id, req.params.jid);
  if (!job) return res.status(404).json({ detail: "No such video" });
  const clip = (job.clips || []).find((c) => c.id === req.params.cid);
  if (!clip) return res.status(404).json({ detail: "No such clip" });
  if (job.status === "queued" || job.status === "running" || clip.status === "rendering") {
    return res.status(409).json({ detail: "This clip is still being made. Try again when it has finished." });
  }
  const b = req.body || {};
  if (b.style && STYLES[b.style]) clip.style = b.style;
  if (b.layout && LAYOUTS[b.layout]) clip.layout = b.layout;
  if (typeof b.captions === "boolean") clip.captions = b.captions;
  if (typeof b.hook === "string") clip.hook = cleanHook(b.hook);
  if (typeof b.title === "string") clip.title = String(b.title).trim().slice(0, 140);
  if (typeof b.description === "string") clip.description = cleanDescription(b.description);
  if (Number.isFinite(Number(b.start))) clip.start = Math.max(0, Number(b.start));
  if (Number.isFinite(Number(b.end)) && Number(b.end) > clip.start + 0.5) clip.end = Math.min(job.duration || 1e9, Number(b.end));
  clip.status = "rendering";
  clip.version = (clip.version || 1) + 1;
  bump(req.user.id);
  res.json(publicJob(job));
  setImmediate(async () => {
    try {
      await renderClipFile(job, clip);
      clip.status = "done";
      clip.made_at = nowSec();
    } catch (err) {
      clip.status = "error";
      clip.error = String(err?.message || "Render failed").slice(0, 240);
    }
    bump(req.user.id);
  });
});

app.delete("/api/jobs/:jid", (req, res) => {
  const job = getUserJob(req.user.id, req.params.jid);
  if (!job) return res.status(404).json({ detail: "No such video" });
  if (["queued", "running", "live"].includes(job.status)) {
    return res.status(409).json({ detail: "This is still being worked on. Wait for it to finish first." });
  }
  deleteJobFiles(req.user.id, job.id);
  res.json({ ok: true });
});

app.delete("/api/jobs/:jid/clips/:cid", (req, res) => {
  const job = getUserJob(req.user.id, req.params.jid);
  if (!job) return res.status(404).json({ detail: "No such video" });
  const idx = (job.clips || []).findIndex((c) => c.id === req.params.cid);
  if (idx === -1) return res.status(404).json({ detail: "No such clip" });
  const clip = job.clips[idx];
  if (clip.status === "rendering") return res.status(409).json({ detail: "This clip is being made right now." });
  fs.rmSync(path.join(job.dir, "clips", clip.file), { force: true });
  fs.rmSync(path.join(job.dir, "clips", clip.cover), { force: true });
  job.clips.splice(idx, 1);
  bump(req.user.id);
  res.json({ ok: true });
});

app.post("/api/bulk/delete", (req, res) => {
  const uid = req.user.id;
  const vids = Array.isArray(req.body?.videos) ? req.body.videos.slice(0, 300) : [];
  const clips = Array.isArray(req.body?.clips) ? req.body.clips.slice(0, 300) : [];
  let deleted = 0;
  for (const jid of vids) {
    const j = getUserJob(uid, jid);
    if (j && !["queued", "running", "live"].includes(j.status) && deleteJobFiles(uid, jid)) deleted += 1;
  }
  for (const pair of clips) {
    if (!Array.isArray(pair) || pair.length !== 2) continue;
    const j = getUserJob(uid, pair[0]);
    if (!j) continue;
    const idx = (j.clips || []).findIndex((c) => c.id === pair[1]);
    if (idx !== -1 && j.clips[idx].status !== "rendering") {
      const c = j.clips[idx];
      fs.rmSync(path.join(j.dir, "clips", c.file), { force: true });
      fs.rmSync(path.join(j.dir, "clips", c.cover), { force: true });
      j.clips.splice(idx, 1);
      deleted += 1;
    }
  }
  bump(uid);
  res.json({ ok: true, deleted });
});

app.get("/api/clips.zip", (req, res) => {
  const uid = req.user.id;
  const raw = String(req.query.ids || "");
  const pairs = raw
    .split(",")
    .filter((p) => p.includes("."))
    .slice(0, 300)
    .map((p) => p.split(".", 2));
  const files = [];
  for (const [jid, cid] of pairs) {
    const j = getUserJob(uid, jid);
    const c = j?.clips?.find((x) => x.id === cid && x.status === "done");
    if (!c) continue;
    const fp = path.join(j.dir, "clips", c.file);
    if (fs.existsSync(fp)) files.push({ fp, name: `${clipTitleName(c, cid)}.mp4` });
  }
  if (!files.length) return res.status(400).json({ detail: "No ready clips selected." });
  res.setHeader("Content-Type", "application/zip");
  res.setHeader("Content-Disposition", `attachment; filename="peakcut-clips-${files.length}.zip"`);
  res.setHeader("Cache-Control", "private, no-store");
  const archive = archiver("zip", { zlib: { level: 0 } });
  archive.on("error", () => res.end());
  archive.pipe(res);
  const seen = new Map();
  for (const f of files) {
    const n = (seen.get(f.name) || 0) + 1;
    seen.set(f.name, n);
    const name = n === 1 ? f.name : f.name.replace(/\.mp4$/, `-${n}.mp4`);
    archive.file(f.fp, { name });
  }
  archive.finalize();
});

app.get("/media/:jid/:name", (req, res) => {
  const name = req.params.name;
  if (!/^[\w\-]+\.(mp4|jpg)$/.test(name)) return res.status(404).end();
  const job = getUserJob(req.user.id, req.params.jid);
  if (!job) return res.status(404).end();
  const fp = path.join(job.dir, "clips", name);
  if (!fs.existsSync(fp)) return res.status(404).end();
  res.setHeader("Cache-Control", "private, max-age=300");
  if (String(req.query.download || "") === "1" && name.endsWith(".mp4")) {
    const clip = (job.clips || []).find((c) => c.file === name);
    const saveAs = clip ? `${clipTitleName(clip, path.basename(name, ".mp4"))}.mp4` : name;
    return res.download(fp, saveAs);
  }
  res.sendFile(fp);
});

// ------------------------------------------------------------------ creators & live
function validateChannelBody(body) {
  const chs = body?.channels;
  if (chs !== undefined && (typeof chs !== "object" || chs === null || Array.isArray(chs))) {
    throw new Error("Bad channel list.");
  }
  const links = [String(body?.channel || "").trim()];
  if (chs) {
    for (const [plat, url] of Object.entries(chs)) {
      const u = String(url || "").trim();
      if (u && platformKey(u) !== plat) throw new Error(`That link isn't a ${plat} channel.`);
      links.push(u);
    }
  }
  for (const ch of links) {
    if (ch && !siteAllowed(normalizeUrl(ch))) {
      throw new Error("Channel links must be from YouTube, Twitch or Kick.");
    }
  }
}

app.get("/api/channel-preview", (req, res) => {
  const url = String(req.query.url || "").trim().slice(0, 300);
  if (!url || !siteAllowed(normalizeUrl(url))) {
    return res.status(400).json({ detail: "Paste a YouTube, Twitch or Kick channel link." });
  }
  const norm = normalizeUrl(url);
  const pk = platformKey(norm);
  let name = "";
  try {
    name = new URL(norm).pathname.split("/").filter(Boolean).pop() || pk;
    name = name.replace(/^@/, "");
  } catch {
    name = pk;
  }
  res.json({ name, channel: norm, platform: pk, live: false, pic: "" });
});

app.get("/api/creators", (req, res) => res.json(creatorRows(req.user.id)));

app.post("/api/creators", (req, res) => {
  try {
    validateChannelBody(req.body || {});
    const bucket = getCreatorsBucket(req.user.id);
    if (bucket.size >= MAX_CREATORS) {
      return res.status(400).json({ detail: `This server allows ${MAX_CREATORS} creators per account.` });
    }
    const cleaned = cleanCreatorData(req.body || {});
    const c = fixCreator({ ...CREATOR_DEFAULTS, ...cleaned });
    if (!c.name) return res.status(400).json({ detail: "Give the creator a name." });
    const slug =
      c.name
        .toLowerCase()
        .replace(/[^a-z0-9]+/g, "-")
        .replace(/^-+|-+$/g, "")
        .slice(0, 40) || "creator";
    let cid = slug;
    let n = 2;
    while (bucket.has(cid)) cid = `${slug}-${n++}`;
    c.id = cid;
    c.created = nowSec();
    bucket.set(cid, c);
    logCreator(req.user.id, cid, `Workspace created for ${c.name}`);
    bump(req.user.id);
    res.json(c);
  } catch (err) {
    res.status(400).json({ detail: err.message });
  }
});

app.put("/api/creators/:cid", (req, res) => {
  try {
    validateChannelBody(req.body || {});
    const bucket = getCreatorsBucket(req.user.id);
    const existing = bucket.get(req.params.cid);
    if (!existing) return res.status(404).json({ detail: "No such creator" });
    const next = cleanCreatorData(req.body || {});
    if ("channels" in next && !("channel" in next) && !Object.values(next.channels).includes(existing.channel)) {
      existing.channel = "";
    }
    if ("channel" in next && next.channel && !("channels" in next)) {
      const pk = platformKey(next.channel);
      next.channels = { ...existing.channels, ...(pk ? { [pk]: next.channel } : {}) };
    }
    Object.assign(existing, next);
    fixCreator(existing);
    if (existing.min_len >= existing.max_len) {
      return res.status(400).json({ detail: "Shortest clip must be shorter than longest clip." });
    }
    bump(req.user.id);
    res.json(existing);
  } catch (err) {
    res.status(400).json({ detail: err.message });
  }
});

app.delete("/api/creators/:cid", (req, res) => {
  const bucket = getCreatorsBucket(req.user.id);
  if (!bucket.delete(req.params.cid)) return res.status(404).json({ detail: "No such creator" });
  creatorLogs.delete(`${req.user.id}:${req.params.cid}`);
  bump(req.user.id);
  res.json({ ok: true });
});

app.get("/api/creators/:cid/avatar", (_req, res) => res.status(404).end());
app.post("/api/creators/:cid/live", (_req, res) =>
  res.status(501).json({ detail: "Live stream recording requires yt-dlp and is not yet migrated to the Node.js runtime." })
);
app.post("/api/live/:jid/stop", (_req, res) => res.status(404).json({ detail: "This recording has already ended" }));
app.post("/api/live/:jid/clip", (_req, res) => res.status(404).json({ detail: "This recording has already ended" }));

// ------------------------------------------------------------------ AI usage & config
app.get("/api/usage", (req, res) => {
  const uid = req.user.id;
  const bucket = getCreatorsBucket(uid);
  const creatorNames = Object.fromEntries([...bucket.values()].map((c) => [c.id, c.name]));
  const mine = usageRecords.filter((r) => r.user_id === uid);
  const byPurposeMap = new Map();
  const byCreatorMap = new Map();
  const days = [];
  for (let i = 29; i >= 0; i--) days.push(dayKey(nowSec() - 86400 * i));
  const dailyMap = new Map(days.map((d) => [d, { day: d, tokens: 0, calls: 0 }]));
  let totalTok = 0;
  for (const r of mine) {
    const tok = r.tokens_in + r.tokens_out;
    totalTok += tok;
    const p = byPurposeMap.get(r.purpose) || [r.purpose, 0, 0];
    p[1] += tok;
    p[2] += 1;
    byPurposeMap.set(r.purpose, p);
    const ck = r.creator && creatorNames[r.creator] ? creatorNames[r.creator] : "No creator";
    const c = byCreatorMap.get(ck) || [ck, 0, 0];
    c[1] += tok;
    c[2] += 1;
    byCreatorMap.set(ck, c);
    const dk = dayKey(r.t);
    if (dailyMap.has(dk)) {
      dailyMap.get(dk).tokens += tok;
      dailyMap.get(dk).calls += 1;
    }
  }
  const recent = [...mine]
    .sort((a, b) => b.t - a.t)
    .slice(0, 60)
    .map((r) => ({
      t: r.t,
      tokens: r.tokens_in + r.tokens_out,
      purpose: r.purpose,
      where: r.place,
      creator_name: r.creator ? creatorNames[r.creator] || "" : "",
    }));
  res.json({
    ...usageBrief(uid),
    calls_total: mine.length,
    tokens_total: totalTok,
    daily: [...dailyMap.values()],
    by_purpose: [...byPurposeMap.values()].sort((a, b) => b[1] - a[1]),
    by_creator: [...byCreatorMap.values()].sort((a, b) => b[1] - a[1]),
    recent,
  });
});

app.get("/api/ai", (req, res) => {
  if (!requireAdmin(req, res)) return;
  res.json(aiPublic());
});

app.put("/api/ai", (req, res) => {
  if (!requireAdmin(req, res)) return;
  try {
    const b = req.body || {};
    const k = b.key;
    const nextKey = k === undefined || k === null || (typeof k === "string" && !k.trim() && !b.remove_key) ? null : String(k);
    const out = aiSave(b.provider, b.models, b.base_url || "", nextKey);
    bump(req.user.id);
    res.json(out);
  } catch (err) {
    res.status(400).json({ detail: err.message });
  }
});

app.post("/api/ai/models", async (req, res) => {
  if (!requireAdmin(req, res)) return;
  try {
    throttle(`aimodels:${req.user.id}`, 30, 600);
    const b = req.body || {};
    const list = await aiListModels(b.provider, b.base_url, b.key);
    res.json({ models: list });
  } catch (err) {
    const why = aiExplain(err);
    res.status(err.status === 429 ? 429 : 502).json({
      detail: why ? `The service did not give its list of models. ${why}` : `The service did not give its list of models. ${String(err.message).slice(0, 160)}`,
    });
  }
});

app.post("/api/ai/test", async (req, res) => {
  if (!requireAdmin(req, res)) return;
  try {
    throttle(`aitest:${req.user.id}`, 20, 600);
    const out = await aiTest();
    recordUsage(req.user.id, out.tokens || 0, 0, "Connection test");
    res.json(out);
  } catch (err) {
    res.status(err.status === 429 ? 429 : 502).json({
      detail: aiExplain(err) || `The AI did not answer: ${String(err.message).slice(0, 200)}`,
    });
  }
});

// ------------------------------------------------------------------ overview, settings, accounts, posting
app.get("/api/overview", (req, res) => {
  const uid = req.user.id;
  const today = dayKey();
  const cs = [...getCreatorsBucket(uid).values()];
  const js = listUserJobs(uid);
  const myPosts = postsList.filter((p) => p.user === uid);
  const rows = cs.map((c) => {
    const cjs = js.filter((j) => j.creator === c.id);
    const clips = cjs.flatMap((j) => (j.clips || []).filter((k) => k.status === "done"));
    const ps = myPosts.filter((p) => p.creator === c.id);
    const views = ps.reduce((sum, p) => sum + (p.views || 0), 0);
    return {
      id: c.id,
      name: c.name,
      state: c.auto_watch && c.channel ? "waiting" : "idle",
      autopost: Boolean(c.autopost && (c.accounts || []).length),
      clips_today: clips.filter((k) => dayKey(k.made_at || 0) === today).length,
      clips_total: clips.length,
      posted_today: ps.filter((p) => p.status === "posted" && dayKey(p.posted_at || 0) === today).length,
      posted_total: ps.filter((p) => p.status === "posted").length,
      queued: ps.filter((p) => p.status === "scheduled" || p.status === "posting").length,
      failed: ps.filter((p) => p.status === "failed").length,
      views,
      earnings: Number(((views / 1000) * (c.rate_per_1k || 0)).toFixed(2)),
    };
  });
  const days = [];
  for (let i = 13; i >= 0; i--) days.push(dayKey(nowSec() - 86400 * i));
  const dailyMap = new Map(days.map((d) => [d, { day: d, clips: 0, posted: 0, views: 0 }]));
  for (const j of js) {
    for (const k of j.clips || []) {
      const d = dayKey(k.made_at || j.created);
      if (k.status === "done" && dailyMap.has(d)) dailyMap.get(d).clips += 1;
    }
  }
  const s = getSettings(uid);
  res.json({
    paused: Boolean(s.paused),
    creators: rows,
    posts: myPosts.slice(-25).reverse().map(({ user: _u, ...p }) => p),
    daily: [...dailyMap.values()],
    alerts: Boolean(s.discord_webhook || (s.telegram_token && s.telegram_chat)),
    recording: 0,
  });
});

app.get("/api/settings", (req, res) => res.json(publicSettings(req.user.id)));
app.put("/api/settings", (req, res) => {
  const s = getSettings(req.user.id);
  const b = req.body || {};
  for (const k of Object.keys(SETTING_DEFAULTS)) {
    if (!(k in b)) continue;
    if ((k === "discord_webhook" || k === "telegram_token") && b[k] === "saved") continue;
    s[k] = k === "paused" || k === "tour_done" ? Boolean(b[k]) : b[k];
  }
  bump(req.user.id);
  res.json(publicSettings(req.user.id));
});

app.get("/api/accounts", (req, res) => res.json(getUserAccounts(req.user.id)));
app.delete("/api/accounts/:aid", (req, res) => {
  const map = accountsMap.get(req.user.id);
  if (map) map.delete(req.params.aid);
  bump(req.user.id);
  res.json({ ok: true });
});

app.get("/api/apps", (req, res) => {
  if (!requireAdmin(req, res)) return;
  res.json(appsPublic());
});
app.put("/api/apps", (req, res) => {
  if (!requireAdmin(req, res)) return;
  const plat = String(req.body?.platform || "");
  if (!APP_CONFIG[plat]) return res.status(400).json({ detail: "Unknown platform." });
  const key = APP_CONFIG[plat][0];
  const old = appsSaved.get(key) || {};
  const id = String(req.body?.client_id || "").trim() || old.id || "";
  const secret = String(req.body?.client_secret || "").trim() || (old.id === id ? old.secret : "");
  if (!id || !secret) return res.status(400).json({ detail: "Paste both ID and secret." });
  appsSaved.set(key, { id, secret });
  res.json(appsPublic());
});

app.get("/oauth/:platform/start", (req, res) => {
  const p = req.params.platform;
  if (!PLATFORM_NAMES[p]) return res.status(404).end();
  res.redirect(303, `/app/settings/apps?connect_error=${encodeURIComponent(`Connecting ${PLATFORM_NAMES[p]} is not yet configured in this runtime.`)}`);
});
app.get("/oauth/:platform/callback", (_req, res) => {
  res.redirect(303, `/app/settings/apps?connect_error=${encodeURIComponent("OAuth callback is not yet configured.")}`);
});
app.get("/pub/:token.mp4", (_req, res) => res.status(404).end());

app.get("/api/youtube-cookies", (req, res) => {
  if (!requireAdmin(req, res)) return;
  res.json(ytCookiesSaved);
});
app.put("/api/youtube-cookies", (req, res) => {
  if (!requireAdmin(req, res)) return;
  if (req.body?.remove) ytCookiesSaved = { saved: false, updated: 0 };
  else ytCookiesSaved = { saved: true, updated: Math.floor(nowSec()) };
  res.json(ytCookiesSaved);
});

app.post("/api/posts", (_req, res) => {
  res.status(501).json({ detail: "Social auto-posting is not yet migrated to the Node.js runtime. Download your clip to post it manually." });
});
app.post("/api/posts/:pid/:action", (req, res) => {
  const p = postsList.find((x) => x.id === req.params.pid && x.user === req.user.id);
  if (!p) return res.status(404).json({ detail: "No such post" });
  if (req.params.action === "cancel") p.status = "cancelled";
  else if (req.params.action === "retry") p.status = "scheduled";
  else return res.status(404).end();
  res.json({ ok: true });
});

app.post("/api/alerts/test", (_req, res) => {
  res.status(501).json({ detail: "Webhook alerts are not yet migrated." });
});

// ------------------------------------------------------------------ notifications, feedback, storage
app.get("/api/notifications", (req, res) => res.json({ items: notificationsMap.get(req.user.id) || [] }));
app.post("/api/notifications/read", (req, res) => {
  for (const n of notificationsMap.get(req.user.id) || []) n.read = true;
  bump(req.user.id);
  res.json({ ok: true });
});

app.post("/api/feedback", (req, res) => {
  const msg = String(req.body?.message || "").trim();
  if (!msg) return res.status(400).json({ detail: "Write a short message first." });
  const item = {
    id: nextFeedbackId++,
    user_id: req.user.id,
    email: req.user.email,
    kind: String(req.body?.kind || "feedback").slice(0, 30),
    message: msg.slice(0, 2000),
    page: String(req.body?.page || "").slice(0, 100),
    context: String(req.body?.context || "").slice(0, 400),
    status: "open",
    t: nowSec(),
  };
  feedbackList.unshift(item);
  res.json({ ok: true, id: item.id });
});

app.get("/api/me/photo", (_req, res) => res.status(404).end());

app.get("/api/storage", (req, res) => {
  if (!requireAdmin(req, res)) return;
  res.json(diskInfo(false));
});
app.post("/api/storage/open", (req, res) => {
  if (!requireAdmin(req, res)) return;
  res.status(400).json({ detail: "The folder can only be opened on the computer PeakCut runs on." });
});
app.post("/api/storage/pick", (req, res) => {
  if (!requireAdmin(req, res)) return;
  res.status(400).json({ detail: "Type the folder's path instead." });
});
app.put("/api/storage", (req, res) => {
  if (!requireAdmin(req, res)) return;
  if (req.body?.cancel) storagePending = "";
  else if (req.body?.path) storagePending = String(req.body.path).trim();
  res.json(diskInfo(false));
});

app.post("/api/account/delete", (req, res) => {
  const confirm = String(req.body?.confirm || "").trim().toLowerCase();
  if (confirm !== req.user.email.toLowerCase()) {
    return res.status(400).json({ detail: "Type your email address exactly to confirm." });
  }
  const uid = req.user.id;
  for (const jid of [...getUserJobSet(uid)]) deleteJobFiles(uid, jid);
  creatorsMap.delete(uid);
  accountsMap.delete(uid);
  settingsMap.delete(uid);
  if (uid !== LOCAL_USER.id) {
    usersByEmail.delete(req.user.email);
    users.delete(uid);
  }
  res.clearCookie(COOKIE, { path: "/" });
  res.json({ ok: true });
});

// ------------------------------------------------------------------ admin routes
app.get("/api/admin/overview", (req, res) => {
  if (!requireAdmin(req, res)) return;
  const now = nowSec();
  const d7 = now - 7 * 86400;
  const allUsers = [...users.values()];
  const allJobs = [...jobsMap.values()];
  const days = [];
  for (let i = 29; i >= 0; i--) days.push(dayKey(now - 86400 * i));
  const dailyMap = new Map(days.map((d) => [d, { day: d, signups: 0, tokens: 0, calls: 0 }]));
  for (const u of allUsers) {
    const dk = dayKey(u.created_at);
    if (dailyMap.has(dk)) dailyMap.get(dk).signups += 1;
  }
  const totalCalls = usageRecords.length;
  const totalTokens = usageRecords.reduce((s, r) => s + r.tokens_in + r.tokens_out, 0);
  res.json({
    totals: {
      users: allUsers.length,
      verified: allUsers.length,
      disabled: allUsers.filter((u) => u.disabled).length,
      admins: allUsers.filter((u) => u.is_admin).length,
      signups_today: allUsers.filter((u) => dayKey(u.created_at) === dayKey()).length,
      signups_7d: allUsers.filter((u) => u.created_at >= d7).length,
      signups_30d: allUsers.length,
      active_7d: allUsers.filter((u) => (u.last_seen || 0) >= d7).length,
      ai_calls: totalCalls,
      ai_calls_today: usageRecords.filter((r) => dayKey(r.t) === dayKey()).length,
      tokens: totalTokens,
      videos: allJobs.length,
      clips: allJobs.reduce((s, j) => s + (j.clips || []).filter((c) => c.status === "done").length, 0),
      recording: 0,
      working: allJobs.filter((j) => j.status === "queued" || j.status === "running").length,
    },
    daily: [...dailyMap.values()],
    by_purpose: [],
    users: allUsers.map((u) => ({
      id: u.id,
      email: u.email,
      name: u.name,
      role: u.is_admin ? "admin" : "user",
      disabled: Boolean(u.disabled),
      verified: true,
      google: Boolean(u.google_sub),
      created_at: u.created_at,
      last_seen: u.last_seen,
      ai_calls: usageRecords.filter((r) => r.user_id === u.id).length,
      tokens: usageRecords.filter((r) => r.user_id === u.id).reduce((s, r) => s + r.tokens_in + r.tokens_out, 0),
      videos: getUserJobSet(u.id).size,
      clips: listUserJobs(u.id).reduce((s, j) => s + (j.clips || []).filter((c) => c.status === "done").length, 0),
    })),
    log: adminLog.slice(0, 40),
    server: {
      speech_model: false,
      ai_key: aiReady(),
      ai_provider: aiLabel(),
      ai_model: aiCurrent().models[0] || "",
      google: false,
      mail: false,
      free_gb: diskInfo(false).free_gb,
      load: { cpu: 0, ram_free_gb: Number((os.freemem() / 1e9).toFixed(1)), busy: false },
      running: allJobs.filter((j) => j.status === "running").length,
      waiting: allJobs.filter((j) => j.status === "queued").length,
      database: "in-memory",
    },
  });
});

app.get("/api/admin/feedback", (req, res) => {
  if (!requireAdmin(req, res)) return;
  const st = String(req.query.status || "");
  const items = st ? feedbackList.filter((f) => f.status === st) : feedbackList;
  res.json({ items });
});
app.post("/api/admin/feedback/:fid", (req, res) => {
  if (!requireAdmin(req, res)) return;
  const item = feedbackList.find((f) => f.id === Number(req.params.fid));
  if (!item) return res.status(404).json({ detail: "Not found" });
  item.status = String(req.body?.status || "seen");
  res.json({ ok: true });
});
app.get("/api/admin/users/:uid", (req, res) => {
  if (!requireAdmin(req, res)) return;
  const u = users.get(req.params.uid);
  if (!u) return res.status(404).json({ detail: "No such account" });
  res.json({ ...publicUser(u), disabled: Boolean(u.disabled), videos: getUserJobSet(u.id).size });
});
app.post("/api/admin/users/:uid/disabled", (req, res) => {
  if (!requireAdmin(req, res)) return;
  const u = users.get(req.params.uid);
  if (!u) return res.status(404).json({ detail: "No such account" });
  if (u.id === req.user.id) return res.status(400).json({ detail: "You cannot disable your own account." });
  u.disabled = Boolean(req.body?.disabled);
  adminLog.unshift({ t: nowSec(), admin: req.user.email, action: u.disabled ? "disable" : "enable", target: u.email, detail: "" });
  res.json({ ok: true, disabled: u.disabled });
});
app.post("/api/admin/users/:uid/delete", (req, res) => {
  if (!requireAdmin(req, res)) return;
  const u = users.get(req.params.uid);
  if (!u) return res.status(404).json({ detail: "No such account" });
  if (u.id === req.user.id) return res.status(400).json({ detail: "You can't delete your own account from here." });
  if (String(req.body?.confirm || "").trim().toLowerCase() !== u.email.toLowerCase()) {
    return res.status(400).json({ detail: "Type the account's email address exactly to confirm." });
  }
  for (const jid of [...getUserJobSet(u.id)]) deleteJobFiles(u.id, jid);
  usersByEmail.delete(u.email);
  users.delete(u.id);
  adminLog.unshift({ t: nowSec(), admin: req.user.email, action: "delete", target: u.email, detail: "account deleted" });
  res.json({ ok: true });
});
app.get("/api/admin/email-preview", (req, res) => {
  if (!requireAdmin(req, res)) return;
  res.type("html").send("<html><body><p>Email preview is not configured.</p></body></html>");
});
app.post("/api/admin/test-email", (req, res) => {
  if (!requireAdmin(req, res)) return;
  res.status(400).json({ detail: "No email service is set up yet. Add the PEAKCUT_SMTP settings to .env first." });
});

// Fallback for unmapped /api/* routes
app.all("/api/{*splat}", (_req, res) => {
  res.status(501).json({ error: "Not yet migrated", detail: "Not yet migrated" });
});

app.use((err, _req, res, _next) => {
  console.error("[PeakCut]", err?.message || err);
  if (res.headersSent) return;
  res.status(err?.status || 500).json({ detail: err?.message || "Something went wrong." });
});

app.listen(PORT, HOST, () => {
  console.log(`\n  PeakCut is running:  http://${HOST === "0.0.0.0" ? "127.0.0.1" : HOST}:${PORT}`);
  console.log(`  ffmpeg: ${HAS_FFMPEG ? "ok" : "missing"} | ffprobe: ${HAS_FFPROBE ? "ok" : "missing"} | yt-dlp: ${HAS_YTDLP ? "ok" : "not installed"}\n`);
});

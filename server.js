'use strict';
/*
 * صدفة (Sodfa) — anonymous worldwide stranger chat.
 * Real people only. No sign-up: anyone opening the public link can chat
 * immediately after the 18+ confirm. No fake users, no fake counters.
 * Messages are relayed in memory only and never stored; a chat is gone
 * the moment it ends.
 *
 * Matching (per owner, 14 Dec 2026): INSTANT. If anyone is waiting, the
 * newcomer is matched immediately — global pool first. Language and VIP
 * country/gender choices only preference-order candidates, they never
 * delay a match while a partner exists (block list is the only hard rule).
 * VIP users may optionally tick "strict" to wait for their chosen
 * country/gender; strict filters widen automatically after 30s.
 * Choosing a country is VIP-only; free users are random worldwide.
 * Showing the partner's country (derived server-side from IP) is normal
 * for everyone; the raw IP is never sent to any client.
 */
const express = require('express');
const http = require('http');
const path = require('path');
const crypto = require('crypto');
const fs = require('fs');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 3000;
const ADMIN_SECRET = process.env.ADMIN_SECRET || '';
const VIP_SECRET = process.env.VIP_SECRET || ADMIN_SECRET || 'dev-only-change-me';
const TEST_MODE = process.env.TEST_MODE === '1';
const STRICT_WIDEN_MS = Number(process.env.STRICT_WIDEN_MS || 30000);
const DEFAULT_COUNTRY = 'SY'; // final fallback so a concrete country always shows
const ACCOUNTS_FILE = process.env.ACCOUNTS_FILE || path.join(__dirname, 'data', 'accounts.json');
const CONTACT = { // owner sets real links via env; unset = button hidden, never invented
  whatsapp: process.env.CONTACT_WHATSAPP || '',
  telegram: process.env.CONTACT_TELEGRAM || '',
  facebook: process.env.CONTACT_FACEBOOK || '',
};

const app = express();
app.set('trust proxy', true);
app.disable('x-powered-by');
app.use(express.json({ limit: '64kb' }));
app.use((req, res, next) => {
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('Referrer-Policy', 'no-referrer');
  res.setHeader('X-Frame-Options', 'SAMEORIGIN');
  next();
});
app.use(express.static(__dirname, { maxAge: '1h' }));

/* ---------------- helpers ---------------- */
const b64u = (buf) => Buffer.from(buf).toString('base64url');
const hmac = (data) => crypto.createHmac('sha256', VIP_SECRET).update(data).digest('base64url');
function timingEq(a, b) {
  const ba = Buffer.from(String(a)); const bb = Buffer.from(String(b));
  return ba.length === bb.length && crypto.timingSafeEqual(ba, bb);
}
function signPayload(payload) {
  const body = b64u(JSON.stringify(payload));
  return body + '.' + hmac(body);
}
function verifySigned(token) {
  if (typeof token !== 'string' || token.length > 512) return null;
  const [body, sig] = token.split('.');
  if (!body || !sig || !timingEq(sig, hmac(body))) return null;
  try { return JSON.parse(Buffer.from(body, 'base64url').toString('utf8')); } catch { return null; }
}
function flagEmoji(cc) {
  if (!cc || !/^[A-Z]{2}$/.test(cc)) cc = DEFAULT_COUNTRY; // never an unknown-country display
  return String.fromCodePoint(...[...cc].map((c) => 0x1f1e6 + c.charCodeAt(0) - 65));
}
const cleanText = (s, max) => String(s == null ? '' : s).replace(/[\u0000-\u001f\u007f]/g, '').trim().slice(0, max);

/* Basic profanity filter (v1). Replaces, never blocks the whole message. */
const BAD_WORDS = ['fuck', 'shit', 'bitch', 'كس', 'طيز', 'شرموط', 'قحبة', 'منيوك', 'عرص'];
function filterProfanity(text) {
  let out = text;
  for (const w of BAD_WORDS) out = out.split(w).join('*'.repeat(Math.max(3, w.length)));
  return out;
}

/* ---------------- country detection: never "unknown" (owner, 14 Dec 2026) ----------------
 * Layered, always returns a concrete ISO country code:
 *  1. proxy headers (cf-ipcountry / x-vercel-ip-country)
 *  2. server-side IP geolocation, several providers in sequence, cached
 *  3. manually corrected profile country (VIP-only own-country setting)
 *  4. browser timezone -> country, then browser locale region
 *  5. profile country as saved on the device
 *  6. chat-language default, then DEFAULT_COUNTRY
 * The raw IP is never sent to any client; only country code + flag. */
const countryCache = new Map(); // ipHash -> {cc, at}
function clientIp(req) {
  const xff = req.headers['x-forwarded-for'];
  if (xff) return String(xff).split(',')[0].trim();
  return req.socket.remoteAddress || '';
}
function isPrivateIp(ip) {
  return !ip || ip === '::1' || ip.startsWith('127.') || ip.startsWith('10.') ||
    ip.startsWith('192.168.') || /^172\.(1[6-9]|2\d|3[01])\./.test(ip) || ip.startsWith('::ffff:127.');
}
const validCc = (cc) => {
  const v = String(cc || '').toUpperCase();
  return /^[A-Z]{2}$/.test(v) && v !== 'XX' && v !== 'T1' ? v : null;
};
const GEO_PROVIDERS = [
  { url: (ip) => 'https://ipwho.is/' + encodeURIComponent(ip), pick: (j) => j && j.success !== false && j.country_code },
  { url: (ip) => 'https://ipapi.co/' + encodeURIComponent(ip) + '/json/', pick: (j) => j && j.country_code },
  { url: (ip) => 'https://api.country.is/' + encodeURIComponent(ip), pick: (j) => j && j.country },
  { url: (ip) => 'http://ip-api.com/json/' + encodeURIComponent(ip) + '?fields=status,countryCode', pick: (j) => j && j.status === 'success' && j.countryCode },
];
async function countryFromIp(req) {
  if (TEST_MODE && req.headers['x-test-geo-fail'] === '1') return null; // simulate all providers failing
  // Test hook, disabled unless TEST_MODE=1 (never enable in production).
  if (TEST_MODE && req.headers['x-test-country']) {
    const cc = validCc(req.headers['x-test-country']);
    if (cc) return cc;
  }
  const hdr = validCc(req.headers['cf-ipcountry'] || req.headers['x-vercel-ip-country']);
  if (hdr) return hdr;
  const ip = clientIp(req).replace('::ffff:', '');
  if (isPrivateIp(ip)) return null; // local/dev: resolved by browser-signal fallbacks
  const key = crypto.createHash('sha256').update(ip).digest('hex');
  const hit = countryCache.get(key);
  if (hit && Date.now() - hit.at < (hit.cc ? 86400e3 : 300e3)) return hit.cc;
  for (const p of GEO_PROVIDERS) {
    try {
      const ctl = new AbortController();
      const t = setTimeout(() => ctl.abort(), 1500);
      const r = await fetch(p.url(ip), { signal: ctl.signal, headers: { 'User-Agent': 'sodfa-server/1.0' } });
      clearTimeout(t);
      if (!r.ok) continue;
      const cc = validCc(p.pick(await r.json()));
      if (cc) { countryCache.set(key, { cc, at: Date.now() }); return cc; }
    } catch { /* try next provider */ }
  }
  countryCache.set(key, { cc: null, at: Date.now() });
  return null;
}

/* IANA timezone -> country (major zones, grouped). */
const TZ_BY_COUNTRY = {
  SY:['Asia/Damascus'],LB:['Asia/Beirut'],EG:['Africa/Cairo'],IQ:['Asia/Baghdad'],JO:['Asia/Amman'],
  PS:['Asia/Gaza','Asia/Hebron'],SA:['Asia/Riyadh'],AE:['Asia/Dubai'],QA:['Asia/Qatar'],KW:['Asia/Kuwait'],
  BH:['Asia/Bahrain'],OM:['Asia/Muscat'],YE:['Asia/Aden'],DZ:['Africa/Algiers'],MA:['Africa/Casablanca'],
  TN:['Africa/Tunis'],LY:['Africa/Tripoli'],SD:['Africa/Khartoum'],MR:['Africa/Nouakchott'],TR:['Europe/Istanbul','Asia/Istanbul'],
  IR:['Asia/Tehran'],IL:['Asia/Jerusalem','Asia/Tel_Aviv'],CY:['Asia/Nicosia'],AF:['Asia/Kabul'],PK:['Asia/Karachi'],
  IN:['Asia/Kolkata','Asia/Calcutta'],BD:['Asia/Dhaka'],LK:['Asia/Colombo'],NP:['Asia/Kathmandu'],MM:['Asia/Yangon'],
  TH:['Asia/Bangkok'],VN:['Asia/Ho_Chi_Minh'],ID:['Asia/Jakarta','Asia/Makassar','Asia/Jayapura'],MY:['Asia/Kuala_Lumpur'],
  SG:['Asia/Singapore'],PH:['Asia/Manila'],CN:['Asia/Shanghai'],HK:['Asia/Hong_Kong'],TW:['Asia/Taipei'],
  JP:['Asia/Tokyo'],KR:['Asia/Seoul'],MN:['Asia/Ulaanbaatar'],KZ:['Asia/Almaty','Asia/Aqtobe'],UZ:['Asia/Tashkent'],
  TM:['Asia/Ashgabat'],KG:['Asia/Bishkek'],TJ:['Asia/Dushanbe'],AZ:['Asia/Baku'],GE:['Asia/Tbilisi'],AM:['Asia/Yerevan'],
  DE:['Europe/Berlin'],FR:['Europe/Paris'],GB:['Europe/London'],IE:['Europe/Dublin'],ES:['Europe/Madrid'],
  PT:['Europe/Lisbon'],IT:['Europe/Rome'],NL:['Europe/Amsterdam'],BE:['Europe/Brussels'],CH:['Europe/Zurich'],
  AT:['Europe/Vienna'],PL:['Europe/Warsaw'],CZ:['Europe/Prague'],SK:['Europe/Bratislava'],HU:['Europe/Budapest'],
  RO:['Europe/Bucharest'],BG:['Europe/Sofia'],GR:['Europe/Athens'],HR:['Europe/Zagreb'],RS:['Europe/Belgrade'],
  BA:['Europe/Sarajevo'],SI:['Europe/Ljubljana'],MK:['Europe/Skopje'],AL:['Europe/Tirane'],ME:['Europe/Podgorica'],
  UA:['Europe/Kyiv','Europe/Kiev'],BY:['Europe/Minsk'],RU:['Europe/Moscow','Europe/Kaliningrad','Asia/Yekaterinburg','Asia/Novosibirsk','Asia/Krasnoyarsk','Asia/Irkutsk','Asia/Yakutsk','Asia/Vladivostok'],
  SE:['Europe/Stockholm'],NO:['Europe/Oslo'],DK:['Europe/Copenhagen'],FI:['Europe/Helsinki'],IS:['Atlantic/Reykjavik'],
  EE:['Europe/Tallinn'],LV:['Europe/Riga'],LT:['Europe/Vilnius'],MT:['Europe/Malta'],LU:['Europe/Luxembourg'],
  US:['America/New_York','America/Chicago','America/Denver','America/Los_Angeles','America/Phoenix','America/Anchorage','Pacific/Honolulu','America/Detroit','America/Indiana/Indianapolis'],
  CA:['America/Toronto','America/Vancouver','America/Winnipeg','America/Halifax','America/Edmonton','America/Montreal'],
  MX:['America/Mexico_City','America/Tijuana','America/Monterrey'],BR:['America/Sao_Paulo','America/Fortaleza','America/Manaus'],
  AR:['America/Argentina/Buenos_Aires','America/Buenos_Aires'],CL:['America/Santiago'],CO:['America/Bogota'],
  PE:['America/Lima'],VE:['America/Caracas'],EC:['America/Guayaquil'],BO:['America/La_Paz'],PY:['America/Asuncion'],
  UY:['America/Montevideo'],CU:['America/Havana'],DO:['America/Santo_Domingo'],GT:['America/Guatemala'],
  NG:['Africa/Lagos'],GH:['Africa/Accra'],CI:['Africa/Abidjan'],SN:['Africa/Dakar'],CM:['Africa/Douala'],
  KE:['Africa/Nairobi'],ET:['Africa/Addis_Ababa'],TZ:['Africa/Dar_es_Salaam'],UG:['Africa/Kampala'],
  ZA:['Africa/Johannesburg'],AO:['Africa/Luanda'],MZ:['Africa/Maputo'],ZM:['Africa/Lusaka'],ZW:['Africa/Harare'],
  AU:['Australia/Sydney','Australia/Melbourne','Australia/Brisbane','Australia/Perth','Australia/Adelaide'],
  NZ:['Pacific/Auckland'],FJ:['Pacific/Fiji'],
};
const TZ_TO_COUNTRY = {};
for (const [cc, zones] of Object.entries(TZ_BY_COUNTRY)) for (const z of zones) TZ_TO_COUNTRY[z] = cc;
const LANG_DEFAULT_COUNTRY = { ar:'SY', en:'US', tr:'TR', de:'DE', fr:'FR', es:'ES', ru:'RU', pt:'BR', it:'IT', nl:'NL', pl:'PL', uk:'UA', fa:'IR', ur:'PK', hi:'IN', id:'ID', ja:'JP', ko:'KR', zh:'CN', sv:'SE', el:'GR', ro:'RO' };

function sanitizeSignals(raw) {
  const s = raw || {};
  return {
    timezone: cleanText(s.timezone, 64),
    locale: cleanText(s.locale, 35),
    profileCountry: validCc(s.profileCountry),
    profileCountryManual: !!s.profileCountryManual,
    language: cleanText(s.language, 8),
  };
}
async function resolveCountry(req, signals, vip) {
  const sig = sanitizeSignals(signals);
  // Own-country setting is VIP-only: a manually chosen profile country is
  // honoured only for a verified VIP and overrides the IP country. Free
  // users (and spoofed payloads) always keep the auto-detected country.
  if (vip && sig.profileCountryManual && sig.profileCountry) return sig.profileCountry;
  const fromIp = await countryFromIp(req);
  if (fromIp) return fromIp;
  if (TZ_TO_COUNTRY[sig.timezone]) return TZ_TO_COUNTRY[sig.timezone];
  const region = (sig.locale.match(/[-_]([A-Za-z]{2})\b/) || [])[1];
  if (validCc(region)) return validCc(region);
  if (vip && sig.profileCountry) return sig.profileCountry;
  const lang = (sig.locale.split(/[-_]/)[0] || sig.language || '').toLowerCase();
  return LANG_DEFAULT_COUNTRY[lang] || DEFAULT_COUNTRY;
}

/* ---------------- VIP codes & tokens (no database, v1) ----------------
 * Admin generates a signed activation code; user redeems it once and gets
 * a signed VIP token kept in their browser localStorage (30 / 365 days).
 * Used codes are remembered in memory, so a code cannot be redeemed twice
 * while the server stays up. After a restart an unexpired code could be
 * redeemed again — codes expire in 7 days; see README limitations. */
const usedCodes = new Set();


/* ---------------- optional account (VIP persistence only) ----------------
 * Guest entry stays instant with NO sign-up wall. An account exists only so
 * VIP survives across devices: register/login username+password (scrypt),
 * VIP expiry bound to the account, session token in browser localStorage.
 * Storage is a JSON file on disk. NOTE: Render free disk is ephemeral —
 * accounts/VIP bindings can be lost on redeploy/restart; move to an
 * external free database before charging real money at scale (see README). */
let accounts = {};
try { accounts = JSON.parse(fs.readFileSync(ACCOUNTS_FILE, 'utf8')) || {}; } catch { accounts = {}; }
function saveAccounts() {
  try {
    fs.mkdirSync(path.dirname(ACCOUNTS_FILE), { recursive: true });
    const tmp = ACCOUNTS_FILE + '.tmp';
    fs.writeFileSync(tmp, JSON.stringify(accounts));
    fs.renameSync(tmp, ACCOUNTS_FILE);
  } catch (e) { console.error('[accounts] save failed:', e.message); }
}
const hashPassword = (password, salt) =>
  crypto.scryptSync(String(password), salt, 64).toString('hex');
const validUsername = (u) => /^[A-Za-z0-9_.-]{3,24}$/.test(String(u || ''));
function sessionTokenFor(username) {
  return signPayload({ kind: 'session', username, iat: Date.now(), exp: Date.now() + 90 * 86400e3 });
}
function accountFromSession(token) {
  const p = verifySigned(token);
  if (!p || p.kind !== 'session' || Date.now() > p.exp) return null;
  const acc = accounts[p.username];
  return acc ? { username: p.username, acc } : null;
}
const bearer = (req) => String(req.headers.authorization || '').replace(/^Bearer\s+/i, '');
const authAttempts = new Map(); // ipHash -> [timestamps]
function authRateLimited(req) {
  const key = crypto.createHash('sha256').update(clientIp(req)).digest('hex');
  const now = Date.now();
  const arr = (authAttempts.get(key) || []).filter((t) => now - t < 60000);
  arr.push(now); authAttempts.set(key, arr);
  return arr.length > 20;
}
function accountVip(acc) {
  return acc && acc.vipExpiresAt > Date.now() ? { exp: acc.vipExpiresAt } : null;
}

app.get('/api/config', (req, res) => {
  const link = (v) => (/^https:\/\//.test(v || '') ? v : null); // full https links only
  res.json({ contact: { whatsapp: link(CONTACT.whatsapp), telegram: link(CONTACT.telegram), facebook: link(CONTACT.facebook) } });
});

app.post('/api/auth/register', (req, res) => {
  if (authRateLimited(req)) return res.status(429).json({ error: 'too many attempts' });
  const username = String((req.body && req.body.username) || '').trim();
  const password = String((req.body && req.body.password) || '');
  if (!validUsername(username)) return res.status(400).json({ error: 'username 3-24 chars: letters, digits, _ . -' });
  if (password.length < 6 || password.length > 128) return res.status(400).json({ error: 'password at least 6 chars' });
  if (accounts[username]) return res.status(409).json({ error: 'username taken' });
  const salt = crypto.randomBytes(16).toString('hex');
  accounts[username] = { salt, hash: hashPassword(password, salt), createdAt: Date.now(), vipExpiresAt: 0 };
  saveAccounts();
  res.json({ token: sessionTokenFor(username), username, vip: false, vipExpiresAt: null });
});

app.post('/api/auth/login', (req, res) => {
  if (authRateLimited(req)) return res.status(429).json({ error: 'too many attempts' });
  const username = String((req.body && req.body.username) || '').trim();
  const password = String((req.body && req.body.password) || '');
  const acc = accounts[username];
  const ok = acc && timingEq(hashPassword(password, acc.salt), acc.hash);
  if (!ok) return res.status(401).json({ error: 'wrong username or password' });
  const vip = accountVip(acc);
  res.json({ token: sessionTokenFor(username), username, vip: !!vip, vipExpiresAt: vip ? vip.exp : null });
});

app.get('/api/auth/me', (req, res) => {
  const s = accountFromSession(bearer(req));
  if (!s) return res.status(401).json({ error: 'not logged in' });
  const vip = accountVip(s.acc);
  res.json({ username: s.username, vip: !!vip, vipExpiresAt: vip ? vip.exp : null });
});

app.get('/health', (req, res) => res.json({ ok: true, online: clients.size, waiting: queue.length }));

app.get('/api/me-country', async (req, res) => {
  const cc = await resolveCountry(req, {
    timezone: req.query.tz, locale: req.query.locale,
    profileCountry: req.query.country, profileCountryManual: req.query.manual === '1',
    language: req.query.lang,
  });
  res.json({ countryCode: cc, flag: flagEmoji(cc) }); // concrete country, never the IP itself
});

app.post('/api/admin/codes', (req, res) => {
  if (!ADMIN_SECRET) return res.status(503).json({ error: 'ADMIN_SECRET not set on server' });
  if (!timingEq(req.headers['x-admin-secret'] || '', ADMIN_SECRET)) return res.status(401).json({ error: 'bad admin secret' });
  const days = Number(req.body && req.body.days);
  if (![30, 365].includes(days)) return res.status(400).json({ error: 'days must be 30 or 365' });
  const code = signPayload({ kind: 'code', days, nonce: crypto.randomBytes(9).toString('base64url'), exp: Date.now() + 7 * 86400e3 });
  res.json({ code, days, codeExpiresInDays: 7 });
});

app.post('/api/vip/redeem', (req, res) => {
  const code = String((req.body && req.body.code) || '').trim();
  const p = verifySigned(code);
  if (!p || p.kind !== 'code') return res.status(400).json({ error: 'invalid code' });
  if (Date.now() > p.exp) return res.status(400).json({ error: 'code expired' });
  if (usedCodes.has(p.nonce)) return res.status(400).json({ error: 'code already used' });
  usedCodes.add(p.nonce);
  const exp = Date.now() + p.days * 86400e3;
  const token = signPayload({ kind: 'vip', days: p.days, iat: Date.now(), exp });
  const s = accountFromSession(bearer(req) || (req.body && req.body.sessionToken));
  let accountVipExpiresAt = null;
  if (s) { // VIP bound to account: survives across devices when logged in
    const base = Math.max(Date.now(), s.acc.vipExpiresAt || 0);
    s.acc.vipExpiresAt = base + p.days * 86400e3;
    accountVipExpiresAt = s.acc.vipExpiresAt;
    saveAccounts();
  }
  res.json({ token, days: p.days, expiresAt: exp, username: s ? s.username : null, accountVipExpiresAt });
});

function vipFromToken(token) {
  const p = verifySigned(token);
  return p && p.kind === 'vip' && Date.now() < p.exp ? p : null;
}

/* ---------------- chat core ---------------- */
const clients = new Set();   // every connected socket wrapper
let queue = [];              // waiting wrappers
const blocks = new Map();    // anonId -> Set<anonId> (in memory, session-grade)
const reports = new Map();   // anonId -> {count, lastAt} — counts only, no message content
let nextId = 1;

function isBlocked(a, b) {
  return (blocks.get(a.anonId) || new Set()).has(b.anonId) ||
         (blocks.get(b.anonId) || new Set()).has(a.anonId);
}
function send(c, obj) { if (c.ws.readyState === 1) c.ws.send(JSON.stringify(obj)); }
function broadcastStats() {
  const msg = { type: 'stats', online: clients.size, waiting: queue.length };
  for (const c of clients) send(c, msg);
}

const VIP_SKINS = ['diamond', 'royal', 'ruby'];
function publicProfile(c, viewer) {
  const p = c.profile;
  const hidden = !!p.hideIdentity;
  const hideCountry = c.vip && p.hideCountry;
  return {
    nickname: hidden ? null : p.nickname,
    hidden,
    avatar: hidden ? 'anon' : p.avatar,
    photo: !hidden && c.vip ? p.photo : null,       // profile photo is VIP-only
    frame: !hidden && c.vip ? p.frame : null,
    nameColor: !hidden && c.vip ? p.nameColor : null,
    vip: !!c.vip,
    gender: hidden || !(viewer && viewer.vip) ? null : p.gender, // partner gender: VIP viewers only
    language: p.language,
    interests: hidden ? [] : p.interests,
    countryCode: hideCountry ? null : c.countryCode, // shown normally for everyone
    flag: hideCountry ? '🔒' : flagEmoji(c.countryCode), // VIP-hidden, never unknown
    countryHidden: !!hideCountry,
  };
}

/* Preference score only — never a reason to delay (unless strict VIP). */
function score(a, b) {
  let s = 0;
  if (a.profile.language && a.profile.language === b.profile.language) s += 4;
  if (a.vip && a.filters.country && a.filters.country === b.countryCode) s += 8;
  if (b.vip && b.filters.country && b.filters.country === a.countryCode) s += 8;
  if (a.vip && a.filters.gender && a.filters.gender === b.profile.gender) s += 4;
  if (b.vip && b.filters.gender && b.filters.gender === a.profile.gender) s += 4;
  const shared = a.profile.interests.filter((i) => b.profile.interests.includes(i)).length;
  s += Math.min(shared, 3);
  if (a.vip || b.vip) s += 1; // VIP priority flavour in ordering
  return s;
}
function strictSatisfied(c, other) {
  if (!c.vip || !c.filters.strict) return true;
  if (Date.now() - c.joinedAt >= STRICT_WIDEN_MS) return true; // widened
  if (c.filters.country && c.filters.country !== other.countryCode) return false;
  if (c.filters.gender && c.filters.gender !== other.profile.gender) return false;
  if (c.filters.room && c.filters.room !== other.filters.room) return false;
  return true;
}
function compatible(a, b) {
  return a !== b && !a.partner && !b.partner && !isBlocked(a, b) &&
    strictSatisfied(a, b) && strictSatisfied(b, a);
}

function pair(a, b) {
  queue = queue.filter((c) => c !== a && c !== b);
  a.partner = b; b.partner = a;
  a.lastPartner = b; b.lastPartner = a;
  const widened = (c, other) => !!(c.vip && c.filters.strict &&
    ((c.filters.country && c.filters.country !== other.countryCode) ||
     (c.filters.gender && c.filters.gender !== other.profile.gender)));
  send(a, { type: 'matched', partner: publicProfile(b, a), widened: widened(a, b) });
  send(b, { type: 'matched', partner: publicProfile(a, b), widened: widened(b, a) });
  broadcastStats();
}

/* Instant matching: called on every join and once a second (strict widen). */
function tryMatch() {
  // VIP waiters first, then longest waiting.
  queue.sort((x, y) => (y.vip ? 1 : 0) - (x.vip ? 1 : 0) || x.joinedAt - y.joinedAt);
  let progress = true;
  while (progress) {
    progress = false;
    outer:
    for (const a of [...queue]) {
      const candidates = queue.filter((b) => compatible(a, b))
        .sort((x, y) => score(a, y) - score(a, x) || x.joinedAt - y.joinedAt);
      if (candidates.length) { pair(a, candidates[0]); progress = true; break outer; }
    }
  }
}
setInterval(() => { // strict-filter widening + stats freshness
  const before = queue.length;
  tryMatch();
  if (queue.length !== before) broadcastStats();
}, 1000).unref();

function endChat(c, reason, requeue) {
  const partner = c.partner;
  c.partner = null;
  if (partner) {
    partner.partner = null;
    send(partner, { type: 'ended', reason: reason || 'partner-left' });
  }
  send(c, { type: 'ended', reason: reason || 'you-left', self: true });
  if (requeue) joinQueue(c); else broadcastStats();
}
function joinQueue(c) {
  if (c.partner || queue.includes(c)) return;
  c.joinedAt = Date.now();
  queue.push(c);
  send(c, { type: 'waiting', online: clients.size, waiting: queue.length, strict: !!(c.vip && c.filters.strict) });
  tryMatch();           // instant if anyone is waiting
  broadcastStats();
}

const AVATARS = ['cat', 'fox', 'panda', 'owl', 'rabbit', 'turtle', 'fish', 'butterfly', 'bird',
  'rocket', 'planet', 'star', 'moon', 'sun', 'leaf', 'gem', 'wave', 'flame']; // gender-neutral only
const FRAMES = ['gold', 'violet', 'teal', 'rose'];
function sanitizeProfile(raw, vip) {
  const p = raw || {};
  let photo = null;
  if (vip && typeof p.photo === 'string' && p.photo.length < 400000 &&
      /^data:image\/(jpeg|png|webp);base64,/.test(p.photo)) photo = p.photo;
  return {
    nickname: cleanText(p.nickname, 24) || 'Stranger',
    avatar: AVATARS.includes(p.avatar) ? p.avatar : 'star',
    photo,
    frame: vip && FRAMES.includes(p.frame) ? p.frame : null,
    nameColor: vip && /^#[0-9a-fA-F]{6}$/.test(p.nameColor || '') ? p.nameColor : null,
    gender: vip && ['male', 'female'].includes(p.gender) ? p.gender : null, // own gender: VIP-only
    language: cleanText(p.language, 8) || 'ar',
    interests: Array.isArray(p.interests) ? p.interests.map((i) => cleanText(i, 24)).filter(Boolean).slice(0, 6) : [],
    hideIdentity: !!p.hideIdentity,
    hideCountry: vip ? !!p.hideCountry : false,
    country: vip ? validCc(p.country) : null, // own country: VIP-only
    theme: VIP_SKINS.includes(p.theme) && !vip ? 'gold' : (cleanText(p.theme, 24) || 'gold'), // luxury themes VIP-only
  };
}
function sanitizeFilters(raw, vip) {
  const f = raw || {};
  if (!vip) return { country: null, gender: null, room: null, strict: false }; // country choice: VIP only
  return {
    country: /^[A-Z]{2}$/.test(f.country || '') ? f.country : null,
    gender: ['male', 'female'].includes(f.gender) ? f.gender : null,
    room: cleanText(f.room, 32) || null,
    strict: !!f.strict,
  };
}

const server = http.createServer(app);
const wss = new WebSocketServer({ server, path: '/ws', maxPayload: 512 * 1024 });

wss.on('connection', async (ws, req) => {
  const c = {
    id: nextId++, ws, anonId: null, profile: sanitizeProfile({}, false),
    filters: sanitizeFilters({}, false), vip: null, partner: null,
    lastPartner: null, joinedAt: 0, msgTimes: [], imgTimes: [], countryCode: DEFAULT_COUNTRY,
  };
  clients.add(c);
  const q = new URL(req.url, 'http://x').searchParams;
  c.countryCode = await resolveCountry(req, {
    timezone: q.get('tz'), locale: q.get('locale'), profileCountry: q.get('country'),
    profileCountryManual: q.get('manual') === '1', language: q.get('lang'),
  });
  send(c, { type: 'hello', countryCode: c.countryCode, flag: flagEmoji(c.countryCode), online: clients.size });
  broadcastStats();

  ws.on('message', async (data) => {
    let m; try { m = JSON.parse(data.toString()); } catch { return; }
    if (!m || typeof m.type !== 'string') return;

    if (m.type === 'join') {
      c.anonId = cleanText(m.anonId, 64) || ('anon-' + c.id);
      const sess = accountFromSession(m.sessionToken);
      c.username = sess ? sess.username : null;
      c.vip = vipFromToken(m.vipToken) || (sess ? accountVip(sess.acc) : null);
      c.profile = sanitizeProfile(m.profile, !!c.vip);
      c.filters = sanitizeFilters(m.filters, !!c.vip);
      c.countryCode = await resolveCountry(req, Object.assign({}, m.signals, {
        profileCountry: (m.signals && m.signals.profileCountry) || c.profile.country,
        language: (m.signals && m.signals.language) || c.profile.language,
      }), !!c.vip);
      send(c, { type: 'hello', countryCode: c.countryCode, flag: flagEmoji(c.countryCode), online: clients.size });
      send(c, { type: 'vip-status', vip: !!c.vip, expiresAt: c.vip ? c.vip.exp : null, username: c.username || null, theme: c.profile.theme });
      joinQueue(c);
    } else if (m.type === 'country-update') {
      const sess2 = accountFromSession(m.sessionToken);
      const vip2 = c.vip || vipFromToken(m.vipToken) || (sess2 ? accountVip(sess2.acc) : null);
      c.countryCode = await resolveCountry(req, m.signals, !!vip2);
      send(c, { type: 'hello', countryCode: c.countryCode, flag: flagEmoji(c.countryCode), online: clients.size });
    } else if (m.type === 'cancel') {
      queue = queue.filter((x) => x !== c); broadcastStats();
    } else if (m.type === 'msg') {
      if (!c.partner) return;
      const now = Date.now();
      c.msgTimes = c.msgTimes.filter((t) => now - t < 60000);
      if (c.msgTimes.length >= 30) { send(c, { type: 'rate-limited' }); return; }
      c.msgTimes.push(now);
      const text = filterProfanity(cleanText(m.text, 1000));
      if (text) send(c.partner, { type: 'msg', text, at: now }); // relay only, never stored
    } else if (m.type === 'img') {
      // Sending photos in chat: VIP-only, relayed in memory, never stored,
      // deleted with the chat (client wipes messages on end).
      if (!c.partner) return;
      if (!c.vip) { send(c, { type: 'vip-required', feature: 'photo' }); return; }
      const image = typeof m.image === 'string' ? m.image : '';
      if (image.length > 350000 || !/^data:image\/(jpeg|png|webp);base64,[A-Za-z0-9+/=]+$/.test(image)) {
        send(c, { type: 'img-rejected' }); return;
      }
      const now = Date.now();
      c.imgTimes = c.imgTimes.filter((x) => now - x < 60000);
      c.msgTimes = c.msgTimes.filter((x) => now - x < 60000);
      if (c.imgTimes.length >= 10 || c.msgTimes.length >= 30) { send(c, { type: 'rate-limited' }); return; }
      c.imgTimes.push(now); c.msgTimes.push(now);
      send(c.partner, { type: 'img', image, at: now }); // relay only, never stored
    } else if (m.type === 'typing') {
      if (c.partner) send(c.partner, { type: 'typing' });
    } else if (m.type === 'next') {
      if (c.partner) endChat(c, 'next', true);
      else joinQueue(c);
    } else if (m.type === 'leave') {
      if (c.partner) endChat(c, 'left', false);
      queue = queue.filter((x) => x !== c); broadcastStats();
    } else if (m.type === 'block' || m.type === 'report') {
      const target = c.partner || c.lastPartner;
      if (target && c.anonId && target.anonId) {
        if (m.type === 'block') {
          if (!blocks.has(c.anonId)) blocks.set(c.anonId, new Set());
          blocks.get(c.anonId).add(target.anonId); // never matched again (this server run)
        } else {
          const r = reports.get(target.anonId) || { count: 0, lastAt: 0 };
          r.count += 1; r.lastAt = Date.now(); reports.set(target.anonId, r);
          console.log('[report] target reports=%d (no message content stored)', r.count);
        }
      }
      if (c.partner) endChat(c, m.type, false);
      send(c, { type: m.type + '-done' });
    } else if (m.type === 'rematch') {
      // VIP: ask the last partner to chat again; they must accept.
      const target = c.lastPartner;
      if (!c.vip) { send(c, { type: 'vip-required', feature: 'rematch' }); return; }
      if (target && clients.has(target) && !target.partner && !isBlocked(c, target)) {
        target.rematchFrom = c;
        send(target, { type: 'rematch-invite', partner: publicProfile(c, target) });
        send(c, { type: 'rematch-sent' });
      } else send(c, { type: 'rematch-unavailable' });
    } else if (m.type === 'rematch-accept') {
      const from = c.rematchFrom; c.rematchFrom = null;
      if (from && clients.has(from) && !from.partner && !c.partner && !isBlocked(c, from)) {
        queue = queue.filter((x) => x !== c && x !== from);
        pair(c, from);
      }
    }
  });

  ws.on('close', () => {
    clients.delete(c);
    queue = queue.filter((x) => x !== c);
    if (c.partner) { const p = c.partner; c.partner = null; p.partner = null; send(p, { type: 'ended', reason: 'disconnected' }); }
    broadcastStats();
  });
  ws.on('error', () => {});
});

/* heartbeat: drop dead sockets so counts stay real */
setInterval(() => {
  for (const c of clients) { try { c.ws.ping(); } catch { /* closed */ } }
}, 30000).unref();

if (require.main === module) {
  server.listen(PORT, () => console.log('Sodfa listening on http://localhost:' + PORT));
}
module.exports = { server, app };

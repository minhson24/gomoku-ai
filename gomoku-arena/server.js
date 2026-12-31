const http = require('http');
const fs = require('fs');
const path = require('path');
const { execFile } = require('child_process');

const PORT = Number(process.env.PORT || 3456);
const PUBLIC_DIR = path.join(__dirname, 'public');
const ENGINE_DIR = path.join(__dirname, 'engine');
const ENGINE_VER = (process.env.ENGINE || 'v1').toLowerCase();
const ENGINE_EXE = path.join(ENGINE_DIR, ENGINE_VER === 'v8' ? 'gomoku_v8.exe' : 'gomoku_v1.exe');

const LEVELS = {
  casual: { ms: 1200, vctMs: 250, vctDepth: 12, defVctMs: 120, defVctDepth: 10, threads: 4 },
  strong: { ms: 3500, vctMs: 700, vctDepth: 18, defVctMs: 250, defVctDepth: 12, threads: 8 },
  master: { ms: 8500, vctMs: 1400, vctDepth: 24, defVctMs: 450, defVctDepth: 14, threads: 12 },
  max:    { ms: 18000, vctMs: 2800, vctDepth: 28, defVctMs: 900, defVctDepth: 16, threads: 12 },
};

const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.js': 'application/javascript; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.png': 'image/png',
  '.json': 'application/json; charset=utf-8',
};

let activeChild = null;

function sendJson(res, status, data) {
  const body = JSON.stringify(data);
  res.writeHead(status, {
    'Content-Type': 'application/json; charset=utf-8',
    'Cache-Control': 'no-store',
  });
  res.end(body);
}

function readBody(req) {
  return new Promise((resolve, reject) => {
    let raw = '';
    req.on('data', (chunk) => {
      raw += chunk;
      if (raw.length > 1e6) {
        req.destroy();
        reject(new Error('Payload too large'));
      }
    });
    req.on('end', () => resolve(raw));
    req.on('error', reject);
  });
}

function parseEngineOutput(stdout, stderr) {
  const bestMatch = stdout.match(/BEST\s+(\d+)\s+(\d+)\s+SCORE\s+(-?\d+)\s+REASON\s+(\S+)/);
  if (!bestMatch) {
    throw new Error(`Unexpected engine output: ${stdout.trim() || stderr.trim()}`);
  }
  const depthMatch = stderr.match(/DEPTH=(\d+)/);
  const nodesMatch = stderr.match(/NODES=(\d+)/);
  const threadsMatch = stderr.match(/THREADS=(\d+)/);
  const safeMatch = stderr.match(/SAFE=(\d+\/\d+)/);
  const dfpnMatch = stderr.match(/DFPN_ATT\s+res=(-?\d+)\s+nodes=(\d+)/);

  return {
    row: Number(bestMatch[1]),
    col: Number(bestMatch[2]),
    score: Number(bestMatch[3]),
    reason: bestMatch[4],
    depth: depthMatch ? Number(depthMatch[1]) : null,
    nodes: nodesMatch ? Number(nodesMatch[1]) : null,
    threads: threadsMatch ? Number(threadsMatch[1]) : null,
    safe: safeMatch ? safeMatch[1] : null,
    dfpn: dfpnMatch ? { res: Number(dfpnMatch[1]), nodes: Number(dfpnMatch[2]) } : null,
  };
}

function validateCoords(list) {
  if (!Array.isArray(list)) return [];
  const out = [];
  for (const item of list) {
    if (Array.isArray(item) && item.length === 2) {
      const r = Number(item[0]);
      const c = Number(item[1]);
      if (Number.isInteger(r) && Number.isInteger(c) && r >= 0 && r < 15 && c >= 0 && c < 15) {
        out.push(`${r},${c}`);
      }
    }
  }
  return out;
}

const server = http.createServer(async (req, res) => {
  const urlPath = (req.url || '/').split('?')[0];

  if (req.method === 'POST' && urlPath === '/api/cancel') {
    if (activeChild) {
      try { activeChild.kill(); } catch (_) {}
      activeChild = null;
    }
    return sendJson(res, 200, { ok: true });
  }

  if (req.method === 'POST' && urlPath === '/api/move') {
    try {
      const raw = await readBody(req);
      const body = JSON.parse(raw || '{}');
      const black = validateCoords(body.black);
      const white = validateCoords(body.white);
      const aiSide = body.aiSide === 1 ? 1 : 0;
      const cfg = LEVELS[body.level] || LEVELS.master;

      // Kill any stale previous calculation
      if (activeChild) {
        try { activeChild.kill(); } catch (_) {}
        activeChild = null;
      }

      const args = ENGINE_VER === 'v8'
        ? [
            '--weights', 'v8_champion.mixnet',
            '--book', 'v6_book.txt',
            '--side', String(aiSide),
            '--ms', String(cfg.ms),
            '--vct-ms', String(cfg.vctMs),
            '--vct-depth', String(cfg.vctDepth),
            '--def-vct-ms', String(cfg.defVctMs),
            '--def-vct-depth', String(cfg.defVctDepth),
            '--threads', String(cfg.threads),
          ]
        : [
            '--side', String(aiSide),
            '--ms', String(cfg.ms),
          ];
      if (black.length > 0) {
        args.push('--black', ...black);
      }
      if (white.length > 0) {
        args.push('--white', ...white);
      }

      const t0 = Date.now();
      const child = execFile(
        ENGINE_EXE,
        args,
        { cwd: ENGINE_DIR, windowsHide: true, timeout: cfg.ms + 15000 },
        (err, stdout, stderr) => {
          if (activeChild === child) activeChild = null;
          if (err) {
            if (err.killed) {
              return sendJson(res, 499, { cancelled: true, error: 'Cancelled' });
            }
            return sendJson(res, 500, { error: err.message, stderr });
          }
          try {
            const parsed = parseEngineOutput(stdout, stderr);
            parsed.elapsedMs = Date.now() - t0;
            return sendJson(res, 200, parsed);
          } catch (parseErr) {
            return sendJson(res, 500, { error: parseErr.message, stdout, stderr });
          }
        }
      );
      activeChild = child;
      req.on('close', () => {
        if (!res.writableEnded && activeChild === child) {
          try { child.kill(); } catch (_) {}
          activeChild = null;
        }
      });
    } catch (err) {
      return sendJson(res, 400, { error: err.message });
    }
    return;
  }

  // Serve static files
  const safePath = urlPath === '/' ? '/index.html' : urlPath;
  const fullPath = path.normalize(path.join(PUBLIC_DIR, safePath));
  if (!fullPath.startsWith(PUBLIC_DIR)) {
    res.writeHead(403);
    return res.end('Forbidden');
  }

  fs.readFile(fullPath, (err, content) => {
    if (err) {
      res.writeHead(404);
      return res.end('Not found');
    }
    const ext = path.extname(fullPath).toLowerCase();
    res.writeHead(200, { 'Content-Type': MIME[ext] || 'application/octet-stream' });
    res.end(content);
  });
});

server.listen(PORT, '127.0.0.1', () => {
  console.log(`GOMOKU_ARENA_READY (${ENGINE_VER}) http://localhost:${PORT}`);
});

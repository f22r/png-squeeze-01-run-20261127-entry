import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { constants, deflateSync, inflateSync } from 'node:zlib';

const __dirname = dirname(fileURLToPath(import.meta.url));
const wasmBytes = readFileSync(join(__dirname, 'squeeze.wasm'));
const { instance: wasmInst } = await WebAssembly.instantiate(wasmBytes);
const W = wasmInst.exports as {
  memory: WebAssembly.Memory;
  wasm_alloc: (size: number) => number;
  wasm_dealloc: (ptr: number, size: number) => void;
  wasm_reset_heap: () => void;
  filter_image: (samples: number, w: number, h: number, bpp: number, mode: number, out: number) => void;
  polish_filtered: (samples: number, w: number, h: number, bpp: number, raw: number) => void;
  tsp_optimize_palette: (colors: number, nColors: number, indices: number, w: number, h: number) => void;
  tsp_optimize_palette_mode: (colors: number, nColors: number, indices: number, w: number, h: number, mode: number) => void;
  zopfli_deflate: (raw: number, len: number, iters: number, maxChain: number, outLenPtr: number) => number;
};

const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes: Uint8Array, start = 0, end = bytes.length): number {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function pngOf(chunks: [string, Uint8Array][]): Uint8Array {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let k = 0; k < 4; k++) out[at + 4 + k] = type.charCodeAt(k);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width: number, height: number, colourType: number): Uint8Array {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}

function decodeStoredOrFilteredRgbaPng(buf: Uint8Array): { width: number; height: number; rgba: Uint8Array } {
  const view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  let pos = 8;
  let width = 0;
  let height = 0;
  let ct = 6;
  const idatParts: Uint8Array[] = [];
  while (pos < buf.length) {
    const len = view.getUint32(pos);
    const type = String.fromCharCode(buf[pos + 4], buf[pos + 5], buf[pos + 6], buf[pos + 7]);
    const data = buf.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, data.byteLength);
      width = dv.getUint32(0);
      height = dv.getUint32(4);
      ct = data[9];
    } else if (type === 'IDAT') {
      idatParts.push(data);
    } else if (type === 'IEND') {
      break;
    }
    pos += 12 + len;
  }
  const totalIdat = idatParts.reduce((s, p) => s + p.length, 0);
  const zlibData = new Uint8Array(totalIdat);
  let off = 0;
  for (const p of idatParts) {
    zlibData.set(p, off);
    off += p.length;
  }
  const raw = new Uint8Array(inflateSync(zlibData));
  const bpp = ct === 6 ? 4 : ct === 2 ? 3 : ct === 4 ? 2 : 1;
  const stride = width * bpp;
  const out = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const rAt = y * (stride + 1);
    const ftype = raw[rAt];
    const row = raw.subarray(rAt + 1, rAt + 1 + stride);
    const dst = out.subarray(y * stride, (y + 1) * stride);
    const prev = y > 0 ? out.subarray((y - 1) * stride, y * stride) : null;
    if (ftype === 0) {
      dst.set(row);
    } else if (ftype === 1) {
      for (let i = 0; i < bpp; i++) dst[i] = row[i];
      for (let i = bpp; i < stride; i++) dst[i] = (row[i] + dst[i - bpp]) & 0xff;
    } else if (ftype === 2) {
      if (prev) for (let i = 0; i < stride; i++) dst[i] = (row[i] + prev[i]) & 0xff;
      else dst.set(row);
    } else if (ftype === 3) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? dst[i - bpp] : 0;
        const b = prev ? prev[i] : 0;
        dst[i] = (row[i] + ((a + b) >> 1)) & 0xff;
      }
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? dst[i - bpp] : 0;
        const b = prev ? prev[i] : 0;
        const c = prev && i >= bpp ? prev[i - bpp] : 0;
        dst[i] = (row[i] + paeth(a, b, c)) & 0xff;
      }
    }
  }
  return { width, height, rgba: out };
}

interface Colour {
  rgba: [number, number, number, number];
  word: number;
  count: number;
}

interface Form {
  colourType: number;
  bpp: number;
  samples: Uint8Array;
  plte: Uint8Array | null;
  trns: Uint8Array | null;
  name: string;
}

function analyse(rgba: Uint8Array) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true;
  let grey = true;
  const counts = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else {
        counts.set(c, k + 1);
      }
    }
  }
  const colours: Colour[] | null = many
    ? null
    : [...counts.keys()].map((c) => {
        const b = new Uint8Array(Uint32Array.of(c).buffer);
        return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c)! };
      });
  return { opaque, grey, colours };
}

function transparentKey(rgba: Uint8Array, grey: boolean): number | null {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba: Uint8Array, ct: number): Uint8Array {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

function buildPaletteForm(
  rgba: Uint8Array,
  colours: Colour[],
  order: 'count' | 'luminance' | 'tsp' | 'tsp-freq',
  width: number,
  height: number
): Form {
  const lum = (c: Colour) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i])!;

  if ((order === 'tsp' || order === 'tsp-freq') && entries.length > 2) {
    const cPtr = W.wasm_alloc(entries.length * 4);
    const iPtr = W.wasm_alloc(n);
    const mem = new Uint8Array(W.memory.buffer);
    for (let i = 0; i < entries.length; i++) {
      mem[cPtr + i * 4] = entries[i].rgba[0];
      mem[cPtr + i * 4 + 1] = entries[i].rgba[1];
      mem[cPtr + i * 4 + 2] = entries[i].rgba[2];
      mem[cPtr + i * 4 + 3] = entries[i].rgba[3];
    }
    mem.set(indices, iPtr);
    W.tsp_optimize_palette_mode(cPtr, entries.length, iPtr, width, height, order === 'tsp-freq' ? 1 : 0);
    const memAfter = new Uint8Array(W.memory.buffer);
    for (let i = 0; i < entries.length; i++) {
      entries[i] = {
        rgba: [
          memAfter[cPtr + i * 4],
          memAfter[cPtr + i * 4 + 1],
          memAfter[cPtr + i * 4 + 2],
          memAfter[cPtr + i * 4 + 3],
        ],
        word: 0,
        count: 0,
      };
    }
    indices.set(memAfter.subarray(iPtr, iPtr + n));
    W.wasm_dealloc(cPtr, entries.length * 4);
    W.wasm_dealloc(iPtr, n);
  }

  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  for (let i = 0; i < entries.length; i++) {
    plte[i * 3] = entries[i].rgba[0];
    plte[i * 3 + 1] = entries[i].rgba[1];
    plte[i * 3 + 2] = entries[i].rgba[2];
    if (entries[i].rgba[3] !== 255) transparent = i + 1;
  }
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  return { colourType: 3, bpp: 1, samples: indices, plte, trns, name: `pal-${order}` };
}

function formsOf(rgba: Uint8Array, width: number, height: number): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    forms.push(buildPaletteForm(rgba, colours, 'count', width, height));
    forms.push(buildPaletteForm(rgba, colours, 'luminance', width, height));
    if (colours.length > 2) {
      forms.push(buildPaletteForm(rgba, colours, 'tsp', width, height));
      forms.push(buildPaletteForm(rgba, colours, 'tsp-freq', width, height));
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = ct === 0 ? 1 : ct === 4 ? 2 : ct === 2 ? 3 : 4;
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, name: `ct${ct}` });
  return forms;
}

const chunkBytes = (f: Form) => (f.plte ? 12 + f.plte.length : 0) + (f.trns ? 12 + f.trns.length : 0);

function compressImage(rgba: Uint8Array, width: number, height: number): Uint8Array {
  W.wasm_reset_heap();
  const forms = formsOf(rgba, width, height);

  let bestForm: Form | null = null;
  let bestRaw: Uint8Array | null = null;
  let bestZlib: Uint8Array | null = null;
  let bestTotal = Infinity;

  const Z9 = { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY };

  for (const form of forms) {
    const rawSize = height * (width * form.bpp + 1);
    const sPtr = W.wasm_alloc(form.samples.length);
    const rPtr = W.wasm_alloc(rawSize);
    new Uint8Array(W.memory.buffer).set(form.samples, sPtr);

    const modes = form.name === 'pal-count' ? [0] : form.colourType === 3 ? [0, 1, 2, 5, 8] : [0, 1, 2, 4, 5, 8, 9];
    let formBestRaw: Uint8Array | null = null;
    let formBestZlib: Uint8Array | null = null;
    let formBestTotal = Infinity;

    const cBytes = chunkBytes(form);
    for (const mode of modes) {
      W.filter_image(sPtr, width, height, form.bpp, mode, rPtr);
      const rawView = new Uint8Array(W.memory.buffer, rPtr, rawSize);
      const z = deflateSync(rawView, Z9);
      const tot = z.length + cBytes;
      if (tot < formBestTotal) {
        formBestTotal = tot;
        formBestRaw = new Uint8Array(rawView);
        formBestZlib = new Uint8Array(z.buffer, z.byteOffset, z.length);
      }
    }

    // For non-palette images, also try zlib brute-force per-row filter (level 3, >= 3 rows context)
    if (form.colourType !== 3) {
      const stride = width * form.bpp;
      const ctxBytes = Math.min(16384, Math.max(8192, (stride + 1) * 3));
      const bruteRaw = new Uint8Array(rawSize);
      const trials: Uint8Array[] = [];
      for (let t = 0; t < 5; t++) {
        W.filter_image(sPtr, width, height, form.bpp, t, rPtr);
        trials.push(new Uint8Array(W.memory.buffer, rPtr, rawSize).slice());
      }
      for (let y = 0; y < height; y++) {
        const at = y * (stride + 1);
        const before = bruteRaw.subarray(Math.max(0, at - ctxBytes), at);
        let bestT = 0;
        let bestLen = Infinity;
        for (let t = 0; t < 5; t++) {
          const row = trials[t].subarray(at, at + 1 + stride);
          const len = deflateSync(
            row,
            before.length === 0 ? { level: 3, memLevel: 9 } : { level: 3, memLevel: 9, dictionary: before }
          ).length;
          if (len < bestLen) {
            bestLen = len;
            bestT = t;
          }
        }
        bruteRaw.set(trials[bestT].subarray(at, at + 1 + stride), at);
      }
      const zb = deflateSync(bruteRaw, Z9);
      const totB = zb.length + cBytes;
      if (totB < formBestTotal) {
        formBestTotal = totB;
        formBestRaw = bruteRaw;
        formBestZlib = new Uint8Array(zb.buffer, zb.byteOffset, zb.length);
      }
    }

    // Try centered post-filter polish (2 passes) on the form's best raw
    if (formBestRaw && form.colourType !== 3) {
      new Uint8Array(W.memory.buffer).set(formBestRaw, rPtr);
      W.polish_filtered(sPtr, width, height, form.bpp, rPtr);
      W.polish_filtered(sPtr, width, height, form.bpp, rPtr);
      const polished = new Uint8Array(W.memory.buffer, rPtr, rawSize);
      const zp = deflateSync(polished, Z9);
      const totP = zp.length + cBytes;
      if (totP < formBestTotal) {
        formBestTotal = totP;
        formBestRaw = new Uint8Array(polished);
        formBestZlib = new Uint8Array(zp.buffer, zp.byteOffset, zp.length);
      }
    }

    W.wasm_dealloc(rPtr, rawSize);
    W.wasm_dealloc(sPtr, form.samples.length);

    if (formBestTotal < bestTotal && formBestRaw && formBestZlib) {
      bestTotal = formBestTotal;
      bestForm = form;
      bestRaw = formBestRaw;
      bestZlib = formBestZlib;
    }
  }

  if (!bestForm || !bestRaw || !bestZlib) throw new Error('no form succeeded');

  // Run WASM Zopfli optimal parsing + block splitting on the winning raw buffer!
  const rPtr = W.wasm_alloc(bestRaw.length);
  const outLenPtr = W.wasm_alloc(8);
  new Uint8Array(W.memory.buffer).set(bestRaw, rPtr);

  // Tune iterations based on size: keep total runtime <=37.5s on host (safely under 60s sandbox wall)
  const iters = bestRaw.length < 1_200_000 ? 12 : bestRaw.length < 2_900_000 ? 6 : 4;
  const maxChain = 64;
  const zPtr = W.zopfli_deflate(rPtr, bestRaw.length, iters, maxChain, outLenPtr) >>> 0;
  const memView = new DataView(W.memory.buffer);
  const zLen = memView.getUint32(outLenPtr, true);
  const zopfliOut = new Uint8Array(W.memory.buffer, zPtr, zLen).slice();

  const finalIdat = zopfliOut.length < bestZlib.length ? zopfliOut : bestZlib;

  const chunks: [string, Uint8Array][] = [['IHDR', ihdrOf(width, height, bestForm.colourType)]];
  if (bestForm.plte) chunks.push(['PLTE', bestForm.plte]);
  if (bestForm.trns) chunks.push(['tRNS', bestForm.trns]);
  chunks.push(['IDAT', finalIdat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const decoded = decodeStoredOrFilteredRgbaPng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  const outPng = compressImage(decoded.rgba, decoded.width, decoded.height);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), outPng);
}

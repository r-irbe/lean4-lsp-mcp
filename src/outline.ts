// src/outline.ts
// Pure source/LSP outline builder for `lean_file_outline`.
//
// LSP documentSymbol supplies authoritative ranges when a Lean session is
// available. The lexical pass supplies imports and declaration kinds and is
// also a deterministic fallback, so an outline never requires a build.

export interface LeanOutlineDeclaration {
  name: string;
  kind: string;
  startLine: number; // 1-based
  endLine: number;   // 1-based
  typeSignature?: string;
}

export interface LeanFileOutline {
  imports: string[];
  declarations: LeanOutlineDeclaration[];
  totalDeclarations: number;
  truncated: boolean;
}

const DECLARATION_KINDS = [
  "theorem", "lemma", "def", "abbrev", "instance", "class", "structure",
  "inductive", "coinductive", "axiom", "constant", "opaque", "example",
] as const;
const DECLARATION_KIND_SET = new Set<string>(DECLARATION_KINDS);
const MODIFIERS = "public|private|protected|noncomputable|unsafe|partial|nonrec|meta|mutual";
const DECL_LINE_RE = new RegExp(
  `^\\s*(?:@\\[[^\\]]*\\]\\s*)*(?:(?:${MODIFIERS})\\s+)*(${DECLARATION_KINDS.join("|")})\\b(.*)$`,
);
const ATTR_PREFIX_RE = /^(?:\s|@\[[^\]]*\])*/;
const MAX_SIGNATURE_CHARS = 600;

/** Mask comments while preserving UTF-16 length, line breaks, and string literals. */
export function maskLeanComments(source: string): string {
  const chars = source.split("");
  let i = 0;
  let blockDepth = 0;
  let inString = false;
  while (i < chars.length) {
    const c = chars[i];
    const n = chars[i + 1];
    if (blockDepth > 0) {
      if (c === "/" && n === "-") {
        chars[i] = " "; chars[i + 1] = " "; blockDepth++; i += 2;
      } else if (c === "-" && n === "/") {
        chars[i] = " "; chars[i + 1] = " "; blockDepth--; i += 2;
      } else {
        if (c !== "\n" && c !== "\r") chars[i] = " ";
        i++;
      }
    } else if (inString) {
      if (c === "\\" && i + 1 < chars.length) i += 2;
      else {
        if (c === '"') inString = false;
        i++;
      }
    } else if (c === "-" && n === "-") {
      chars[i] = " "; chars[i + 1] = " "; i += 2;
      while (i < chars.length && chars[i] !== "\n") chars[i++] = " ";
    } else if (c === "/" && n === "-") {
      chars[i] = " "; chars[i + 1] = " "; blockDepth = 1; i += 2;
    } else {
      if (c === '"') inString = true;
      i++;
    }
  }
  return chars.join("");
}

function importsFromMasked(masked: string): string[] {
  const imports: string[] = [];
  for (const line of masked.split(/\r?\n/)) {
    const m = line.match(/^\s*(?:(?:public|meta|private|protected)\s+)*import\s+(?:all\s+)?(.+?)\s*$/);
    if (!m) continue;
    for (const token of m[1].split(/\s+/)) {
      if (!token || token === "all" || !/^[^\s;]+$/.test(token)) continue;
      if (!imports.includes(token)) imports.push(token);
    }
  }
  return imports;
}

export function extractLeanImports(source: string): string[] {
  return importsFromMasked(maskLeanComments(source));
}

function wordAt(text: string, index: number, word: string): boolean {
  if (!text.startsWith(word, index)) return false;
  const before = index === 0 ? "" : text[index - 1];
  const after = text[index + word.length] ?? "";
  const ident = /[A-Za-z0-9_']/; 
  return !ident.test(before) && !ident.test(after);
}

/** First top-level body separator, or text.length. */
function headerEnd(text: string): number {
  let round = 0, square = 0, curly = 0;
  let lineStart = true;
  for (let i = 0; i < text.length; i++) {
    const c = text[i];
    if (c === "\n") { lineStart = true; continue; }
    if (lineStart && /\s/.test(c)) continue;
    if (round === 0 && square === 0 && curly === 0) {
      if (c === "|" && lineStart) return i;
      if (c === ":" && text[i + 1] === "=") return i;
      if (c === "=" && text[i + 1] === ">") return i;
      if (wordAt(text, i, "where") || wordAt(text, i, "by")) return i;
    }
    lineStart = false;
    if (c === "(") round++;
    else if (c === ")" && round > 0) round--;
    else if (c === "[") square++;
    else if (c === "]" && square > 0) square--;
    else if (c === "{") curly++;
    else if (c === "}" && curly > 0) curly--;
  }
  return text.length;
}

function cleanSignature(text: string): string {
  const out = text.replace(/\s+/g, " ").trim();
  return out.length > MAX_SIGNATURE_CHARS ? out.slice(0, MAX_SIGNATURE_CHARS - 1) + "..." : out;
}

function stripDeclarationPrefix(header: string, kind: string): string {
  let rest = header.replace(ATTR_PREFIX_RE, "");
  const modifiers = new RegExp(`^(?:(?:${MODIFIERS})\\s+)*`);
  rest = rest.replace(modifiers, "");
  if (DECLARATION_KIND_SET.has(kind)) {
    rest = rest.replace(new RegExp(`^${kind}\\b\\s*`), "");
  }
  return rest;
}

function signatureFromHeader(maskedHeader: string, name: string, kind: string): string | undefined {
  let rest = stripDeclarationPrefix(maskedHeader, kind);
  if (kind !== "instance" && kind !== "example") {
    const candidates = [name, name.split(".").pop() ?? name].filter((n) => n.length > 0);
    let found = -1;
    let used = "";
    for (const candidate of candidates) {
      const at = rest.indexOf(candidate);
      if (at >= 0 && (found < 0 || at < found)) { found = at; used = candidate; }
    }
    if (found >= 0) rest = rest.slice(found + used.length);
  }
  const sig = cleanSignature(rest.slice(0, headerEnd(rest)));
  return sig.length > 0 ? sig : undefined;
}

function parseDeclarationLine(line: string): { kind: string; name: string; nameEnd: number } | undefined {
  const m = line.match(DECL_LINE_RE);
  if (!m) return undefined;
  const kind = m[1];
  const rest = m[2];
  const restStart = m[0].length - rest.length;
  if (kind === "example" || (kind === "instance" && /^\s*(?:[:([{]|$)/.test(rest))) {
    return { kind, name: kind, nameEnd: restStart };
  }
  const nm = rest.match(/^(\s*)(«[^»]+»|[^\s:()\[\]{}]+)/);
  if (!nm) return { kind, name: kind, nameEnd: restStart };
  return { kind, name: nm[2], nameEnd: restStart + nm[0].length };
}

function declarationFromSource(
  maskedLines: string[], startLine: number, maxEndLine: number,
): LeanOutlineDeclaration | undefined {
  const parsed = parseDeclarationLine(maskedLines[startLine] ?? "");
  if (!parsed) return undefined;
  const { kind, name, nameEnd } = parsed;
  let header = (maskedLines[startLine] ?? "").slice(nameEnd);
  const limit = Math.min(maskedLines.length, maxEndLine + 1, startLine + 16);
  for (let i = startLine + 1; i < limit; i++) {
    if (DECL_LINE_RE.test(maskedLines[i])) break;
    const candidate = header + "\n" + maskedLines[i];
    header = candidate;
    if (headerEnd(candidate) < candidate.length) break;
  }
  const typeSignature = cleanSignature(header.slice(0, headerEnd(header)));
  return {
    name, kind, startLine: startLine + 1, endLine: startLine + 1,
    ...(typeSignature ? { typeSignature } : {}),
  };
}

function sourceDeclarations(maskedLines: string[]): LeanOutlineDeclaration[] {
  const declarations: LeanOutlineDeclaration[] = [];
  for (let i = 0; i < maskedLines.length; i++) {
    const d = declarationFromSource(maskedLines, i, maskedLines.length - 1);
    if (d) declarations.push(d);
  }
  // Fallback ranges are lexical, not elaborated: make them useful without
  // pretending they are exact. The next declaration bounds the previous one.
  for (let i = 0; i < declarations.length; i++) {
    const next = declarations[i + 1]?.startLine;
    declarations[i].endLine = next ? Math.max(declarations[i].startLine, next - 1) : maskedLines.length;
  }
  return declarations;
}

function symbolItems(result: unknown): any[] {
  const items: any[] = [];
  const visit = (value: unknown) => {
    if (Array.isArray(value)) {
      for (const item of value) visit(item);
      return;
    }
    if (!value || typeof value !== "object") return;
    const obj = value as any;
    if (Array.isArray(obj.items)) { for (const item of obj.items) visit(item); return; }
    if (obj.range || obj.location) {
      items.push(obj);
      if (Array.isArray(obj.children)) visit(obj.children);
    }
  };
  visit(result);
  return items;
}

function symbolRange(symbol: any): { start: { line: number; character: number }; end: { line: number; character: number } } | undefined {
  const range = symbol?.range ?? symbol?.location?.range;
  if (!range?.start || !range?.end) return undefined;
  if (!Number.isInteger(range.start.line) || !Number.isInteger(range.end.line)) return undefined;
  return range;
}

function detectKind(maskedLines: string[], startLine: number): string {
  for (let i = Math.max(0, startLine); i < Math.min(maskedLines.length, startLine + 4); i++) {
    const m = maskedLines[i].match(DECL_LINE_RE);
    if (m) return m[1];
  }
  return "declaration";
}

function lspDeclarations(maskedLines: string[], result: unknown): LeanOutlineDeclaration[] {
  const declarations: LeanOutlineDeclaration[] = [];
  for (const symbol of symbolItems(result)) {
    const range = symbolRange(symbol);
    const rawName = typeof symbol?.name === "string" ? symbol.name.trim() : "";
    if (!range || !rawName) continue;
    const startLine = Math.max(0, range.start.line);
    const endLine = Math.max(startLine, range.end.line);
    const selectionLine = Number.isInteger(symbol?.selectionRange?.start?.line)
      ? symbol.selectionRange.start.line
      : startLine;
    const kind = detectKind(maskedLines, selectionLine);
    const header = maskedLines.slice(startLine, Math.min(maskedLines.length, endLine + 1, startLine + 40)).join("\n");
    const typeSignature = signatureFromHeader(header, rawName, kind);
    declarations.push({
      name: rawName,
      kind,
      startLine: startLine + 1,
      endLine: endLine + 1,
      ...(typeSignature ? { typeSignature } : {}),
    });
  }
  return declarations;
}

/** Build a bounded outline from source plus an optional LSP documentSymbol result. */
export function buildLeanFileOutline(
  source: string,
  symbols: unknown,
  maxDeclarations = 200,
): LeanFileOutline {
  const masked = maskLeanComments(source);
  const maskedLines = masked.split(/\r?\n/);
  const limit = Number.isInteger(maxDeclarations) && maxDeclarations >= 1 && maxDeclarations <= 1000
    ? maxDeclarations
    : 200;
  const imports = importsFromMasked(masked);
  const lsp = lspDeclarations(maskedLines, symbols);
  const all = (lsp.length > 0 ? lsp : sourceDeclarations(maskedLines))
    .sort((a, b) => a.startLine - b.startLine || a.endLine - b.endLine);
  const deduped: LeanOutlineDeclaration[] = [];
  const seen = new Set<string>();
  for (const d of all) {
    const key = `${d.name}|${d.startLine}`;
    if (seen.has(key)) continue;
    seen.add(key);
    deduped.push(d);
  }
  return {
    imports,
    declarations: deduped.slice(0, limit),
    totalDeclarations: deduped.length,
    truncated: deduped.length > limit,
  };
}
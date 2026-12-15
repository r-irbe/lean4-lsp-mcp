// src/interactive.ts
// Pure helpers for code-action edits, goal extraction, and Hammer premise calls.

export interface LeanTextEdit {
  uri?: string;
  new_text: string;
  start_line: number;
  start_column: number;
  end_line: number;
  end_column: number;
}

export interface NormalizedCodeAction {
  title: string;
  kind?: string;
  is_preferred: boolean;
  edits: LeanTextEdit[];
}

function pushEdit(out: LeanTextEdit[], uri: string | undefined, edit: any): void {
  const range = edit?.range;
  if (!range?.start || !range?.end || typeof edit?.newText !== "string") return;
  out.push({
    ...(uri ? { uri } : {}),
    new_text: edit.newText,
    start_line: Number(range.start.line) + 1,
    start_column: Number(range.start.character) + 1,
    end_line: Number(range.end.line) + 1,
    end_column: Number(range.end.character) + 1,
  });
}

/** Flatten the text-edit portion of an LSP WorkspaceEdit. Resource operations are ignored. */
export function codeActionEdits(edit: unknown): LeanTextEdit[] {
  const out: LeanTextEdit[] = [];
  if (!edit || typeof edit !== "object") return out;
  const workspace = edit as any;
  if (workspace.changes && typeof workspace.changes === "object") {
    for (const [uri, edits] of Object.entries(workspace.changes)) {
      if (!Array.isArray(edits)) continue;
      for (const item of edits) pushEdit(out, uri, item);
    }
  }
  if (Array.isArray(workspace.documentChanges)) {
    for (const change of workspace.documentChanges) {
      if (!change || !Array.isArray(change.edits)) continue;
      const uri = typeof change.textDocument?.uri === "string" ? change.textDocument.uri : undefined;
      for (const item of change.edits) pushEdit(out, uri, item);
    }
  }
  return out;
}

export function normalizeCodeAction(action: unknown): NormalizedCodeAction | undefined {
  if (!action || typeof action !== "object") return undefined;
  const item = action as any;
  if (typeof item.title !== "string" || item.title.length === 0) return undefined;
  return {
    title: item.title,
    ...(typeof item.kind === "string" ? { kind: item.kind } : {}),
    is_preferred: item.isPreferred === true,
    edits: codeActionEdits(item.edit),
  };
}

/** Deduplicate by title while preserving the first occurrence order. */
export function dedupeCodeActions(actions: unknown[]): unknown[] {
  const seen = new Set<string>();
  const out: unknown[] = [];
  for (const action of actions) {
    if (!action || typeof action !== "object") continue;
    const title = (action as any).title;
    if (typeof title !== "string" || seen.has(title)) continue;
    seen.add(title);
    out.push(action);
  }
  return out;
}

/** Remove the markdown fence added by lean_goal's display formatter. */
export function extractGoalText(markdown: string): string {
  const text = String(markdown ?? "").trim();
  const fenced = text.match(/^```(?:lean)?\s*\n([\s\S]*?)\n```$/);
  const goal = (fenced ? fenced[1] : text).trim();
  if (/^No active goals\b/i.test(goal)) return "";
  if (/^(?:Lake LSP error|File not found):/i.test(goal)) return "";
  return goal;
}

export function hammerPremisesFromResponse(data: unknown): string[] {
  const raw = Array.isArray(data)
    ? data
    : (data && typeof data === "object" && Array.isArray((data as any).premises))
      ? (data as any).premises
      : (data && typeof data === "object" && Array.isArray((data as any).results))
        ? (data as any).results
        : [];
  const out: string[] = [];
  for (const item of raw) {
    if (typeof item === "string" && item.length > 0) out.push(item);
    else if (item && typeof item === "object" && typeof (item as any).name === "string") {
      out.push((item as any).name);
    }
  }
  return out;
}

export type FetchLike = (
  url: string,
  init: {
    method: string;
    headers: Record<string, string>;
    body: string;
    signal: AbortSignal;
  },
) => Promise<{ ok: boolean; status: number; json(): Promise<unknown> }>;

/** POST the first goal to a Lean Hammer premise server and return premise names. */
export async function requestHammerPremises(
  goal: string,
  options: {
    baseUrl: string;
    numResults: number;
    timeoutMs?: number;
    fetchImpl?: FetchLike;
  },
): Promise<string[]> {
  const baseUrl = options.baseUrl.replace(/\/+$/, "");
  const fetchImpl = options.fetchImpl ?? (globalThis.fetch as unknown as FetchLike | undefined);
  if (typeof fetchImpl !== "function") {
    throw new Error("environment_unavailable: this Node runtime has no fetch implementation for the Lean Hammer premise server");
  }
  let response: Awaited<ReturnType<FetchLike>>;
  try {
    response = await fetchImpl(`${baseUrl}/retrieve`, {
      method: "POST",
      headers: {
        "content-type": "application/json",
        "user-agent": "lean4-lsp-mcp",
      },
      body: JSON.stringify({ state: goal, new_premises: [], k: options.numResults }),
      signal: AbortSignal.timeout(options.timeoutMs ?? 15_000),
    });
  } catch (err: any) {
    throw new Error(`environment_unavailable: Lean Hammer premise server at ${baseUrl} is unreachable: ${err?.message || err}`);
  }
  if (!response.ok) {
    throw new Error(`Lean Hammer premise server at ${baseUrl} returned HTTP ${response.status}`);
  }
  return hammerPremisesFromResponse(await response.json());
}
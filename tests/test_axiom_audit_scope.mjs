import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { McpServer } from '../src/index.ts';

test('public axiom audit reports source evidence, never transitive formal closure', async () => {
  const previous = process.env.LEAN_SKIP_LSP_FOR_TEST;
  process.env.LEAN_SKIP_LSP_FOR_TEST = '1';
  const root = fs.mkdtempSync(path.join(os.tmpdir(), 'axiom-audit-scope-'));
  const server = new McpServer(root);
  let id = 0;
  async function audit(target, format = 'json') {
    const response = await server.handleMessage({
      jsonrpc: '2.0', id: ++id, method: 'tools/call',
      params: { name: 'lean_metrics', arguments: { action: 'axiom_audit', target, format } },
    });
    assert.ok(response?.result, JSON.stringify(response));
    assert.notEqual(response.result.isError, true, JSON.stringify(response));
    return response.result.content[0].text;
  }
  try {
    fs.writeFileSync(path.join(root, 'Hidden.lean'), 'axiom hidden : False\n');
    fs.writeFileSync(path.join(root, 'Main.lean'), 'import Hidden\ntheorem unsound : False := hidden\n');
    const selected = JSON.parse(await audit('Main.lean'));
    assert.equal(selected.clean, true, 'selected source has no local axiom/sorry');
    assert.equal(selected.evidence_kind, 'source-text-scan');
    assert.equal(selected.transitive_axiom_closure_checked, false);
    assert.equal(selected.gate_eligible, false);
    assert.match(selected.verdict, /SOURCE SCAN CLEAR/);
    const markdown = await audit('Main.lean', 'markdown');
    assert.doesNotMatch(markdown, /Formally closed|zero custom kernel axioms|PASS \(/i);
    assert.match(markdown, /lean_axiom_closure/);
    const whole = JSON.parse(await audit('.'));
    assert.equal(whole.clean, false, 'whole-tree scan must still find the local axiom');
    assert.equal(whole.custom_axioms.length, 1);
    assert.equal(whole.evidence_kind, 'source-text-scan');
    assert.equal(whole.gate_eligible, false);
    assert.match(whole.verdict, /SOURCE SCAN FINDINGS/);
  } finally {
    server.dispose();
    if (previous === undefined) delete process.env.LEAN_SKIP_LSP_FOR_TEST;
    else process.env.LEAN_SKIP_LSP_FOR_TEST = previous;
    // Retain owned fixtures as evidence; no bulk cleanup or user-file deletion.
  }
});

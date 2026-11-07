// Exercise the shipped executable rather than a different analyzer on PATH.
import assert from 'node:assert/strict';
import {test} from 'node:test';
import {spawnSync} from 'node:child_process';
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
const binary=fileURLToPath(new URL('../bin/lean-analyzer',import.meta.url));
const supported=process.platform==='linux'&&process.arch==='x64';
function invoke(args){return spawnSync(binary,args,{encoding:'utf8',env:{PATH:process.env.PATH,LANG:'C.UTF-8'}});}
function fixture(body){const dir=mkdtempSync(path.join(tmpdir(),'native-analyzer-'));const file=path.join(dir,'Example.lean');writeFileSync(file,body);return {dir,file};}
test('shipped analyzer help exposes structured lint formats',{skip:!supported},()=>{const r=invoke(['lint','--help']);assert.equal(r.status,0,r.stderr);assert.match(r.stdout,/--format=text\|json\|ndjson/);});
test('shipped analyzer JSON scans the requested SAIR source',{skip:!supported},()=>{const f=fixture('def tiny : Nat := 0\n');try{const r=invoke(['lint',f.file,'--profile=sair','--format=json']);assert.equal(r.status,0,r.stderr);let j;assert.doesNotThrow(()=>{j=JSON.parse(r.stdout)});assert.equal(j.schema_version,1);assert.equal(j.file_count,1);assert.equal(j.files[0].path,f.file);assert.equal(j.files[0].module.sair_profile_requested,true);assert.equal(j.files[0].module.sair_audit_active,true);}finally{rmSync(f.dir,{recursive:true,force:true});}});
test('shipped analyzer NDJSON contains a file record',{skip:!supported},()=>{const f=fixture('def tiny : Nat := 0\n');try{const r=invoke(['lint',f.file,'--profile=sair','--format=ndjson']);assert.equal(r.status,0,r.stderr);let records;assert.doesNotThrow(()=>{records=r.stdout.trim().split('\n').map(line=>JSON.parse(line))});assert.ok(records.some(x=>x.record==='file'&&x.path===f.file));}finally{rmSync(f.dir,{recursive:true,force:true});}});
test('shipped analyzer rejects unsupported structured formats',{skip:!supported},()=>{const f=fixture('def tiny : Nat := 0\n');try{const r=invoke(['lint',f.file,'--format=xml']);assert.equal(r.status,2);assert.match(r.stderr,/Invalid --format/);}finally{rmSync(f.dir,{recursive:true,force:true});}});

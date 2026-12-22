#!/usr/bin/env python3
"""Strict source audit of the random 3-SAT threshold. Never runs Lean.

Modes: --make-index for release assembly only (freeze the resulting JSON);
--index for verification of an unpacked export on a different computer.
Audit files are placed alongside, not imported by, the main development.
"""
from argparse import ArgumentParser
from collections import Counter
from collections import defaultdict
from hashlib import sha1, sha256
import json
from pathlib import Path
import re

ROOT = "SATReleaseModelAudit"
CORE = "SATReverseThresholdActual"
NUMERICAL = "SATDotSelectedActual"
REALIZATION = "SATReverseRealization"
STANDARD = {"Init", "Lean", "Std", "Mathlib", "Batteries", "Aesop",
            "Qq", "Plausible", "ProofWidgets", "ImportGraph"}
COMPONENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
HEADER = re.compile(r"(?m)^ *(((?:public|private|meta) +)*import +(?:all +)?)([A-Za-z0-9_.']+)[ \t]*$")
BAD = re.compile(r"\b(sorry|admit|native_decide|skipKernelTC|ofReduceBool|implemented_by|externallyValid)\b|(?m:^\s*(?:private |protected |public )*axiom\s+)")
DECL = re.compile(r"^ *(?:(?:public|protected|noncomputable|partial|unsafe|meta) +)*(?:def|theorem|lemma|abbrev|structure|inductive|class) +([\w.'′″‴₀-₉ₐ-ₜ]+)(?=\s|\[|\(|\{|:|=|$)")
TOK = re.compile(r'/-|-/|--|"')
HERE = Path(__file__).resolve().parent
SOURCES = HERE / "SOURCE-ROOTS.tsv"
OBJ = {".olean", ".ilean", ".ir", ".server", ".private"}

def die(msg):
    raise SystemExit(msg)

def safe(path, root):
    if not path.is_file() or path.is_symlink() or not path.resolve().is_relative_to(root):
        die("missing, linked, or nonportable source: "+str(path))
    for p in path.relative_to(root).parents:
        if (root/p).is_symlink():
            die("symlink in source path: "+str(root/p))
    return path

def modpath(n):
    parts = n.split(".")
    if not all(COMPONENT.fullmatch(x) for x in parts):
        die("invalid module "+n)
    return Path(*parts).with_suffix(".lean")

def decomment(s):
    out = []
    limit = 0
    depth = 0
    while (m:=TOK.search(s,limit)):
        if not depth:
            out.append(s[limit:m.start()])
        else:
            out.append("\n"*s[limit:m.start()].count("\n"))
        mark = m.group()
        limit = m.end()
        if mark == "/-":
            depth += 1
            out.append(" ")
        elif depth:
            if mark == "-/":
                depth -= 1
            else:
                # Comments nest, even where they have quote-like text.
                limit = m.start()+1 if mark.startswith('"') else limit
        elif mark == "--":
            at = s.find("\n",limit)
            limit = len(s) if at < 0 else at
            out.append(" ")
        elif mark == '"':
            pos = s.find('"',limit)
            while pos >= 0:
                b = pos-1
                while b>=limit and s[b]=="\\":
                    b -= 1
                if (pos-1-b)%2==0:
                    break
                pos = s.find('"',pos+1)
            if pos < 0:
                die("unterminated Lean string literal")
            out.append('""'+"\n"*s[limit:pos].count("\n"))
            limit = pos+1
        else:
            out.append(mark)
    if depth:
        die("unterminated Lean comment")
    return "".join(out)+s[limit:]

def parse(p):
    raw = p.read_bytes()
    stripped = decomment(raw.decode("utf-8"))
    h = HEADER.findall(stripped)
    import_lines = re.findall(r"(?m)^ *(?:(?:public|private|meta) +)*import\b.*",stripped)
    if len(h) != len(import_lines):
        die("unparsed import in "+str(p))
    violation = BAD.search(stripped)
    if violation:
        die("unaccepted proof directive in "+str(p)+": "+violation.group())
    git_blob=sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    return sha256(raw).hexdigest(), git_blob, [x[-1] for x in h], stripped

def definitions(text):
    ns, scopes, out = [], [], []
    for line in text.splitlines():
        s=line.strip().split()
        if not s:
            continue
        if s[0] in {"namespace","section"} or s[:2] == ["noncomputable","section"]:
            if s[0]=="namespace" and len(s)==2:
                ns.append(s[1]);scopes.append(s[1])
            else:
                scopes.append(None)
        elif s[0]=="end" and len(s)<=2 and scopes:
            tail=scopes.pop()
            if tail is not None:
                ns.pop()
        match=DECL.match(line)
        if match:
            name=match.group(1)
            if name.startswith("_root_."):
                out.append(name[7:])
            else:
                out.append(".".join(ns+[name]))
    return out

def source_roots(project, generated):
    project = project.resolve()
    if HERE != project / "proofs" / "sat3":
        die("run the verifier from the intact Lean project export")
    roots = {"shared": project, "checked-in": HERE}
    # The Lake build and this independent audit use the very same compact
    # certificates. An external, separately reproduced copy is also allowed.
    certificates = HERE / "certificates" if generated is None else generated
    if not certificates.is_dir() or certificates.is_symlink():
        die("expected the compact certificates or the output of pack_certificates.py")
    if generated is not None and certificates.resolve().is_relative_to(project):
        die("alternate compact certificate sources must be outside the project")
    roots["generated"] = certificates.resolve()
    indices = {}
    for row in SOURCES.read_text(encoding="utf-8").splitlines():
        if not row or row.startswith("#"):
            continue
        n, k = row.split("\t")
        modpath(n)
        if n in indices or k not in {"shared","checked-in","generated"}:
            die("invalid or duplicate source-root row: " + n)
        if k == "shared" and not n.startswith("Response."):
            die("only Response modules may come from the shared project")
        indices[n] = k
    return roots, indices


def check(src, root, audit=None, generated=None):
    roots, indices = source_roots(src, generated)
    used = set()
    def locate(n, p):
        if n not in indices:
            die("missing source-root row for " + n)
        k = indices[n]
        used.add(n)
        return safe(roots[k]/p, roots[k])
    records, state, names = {}, {}, defaultdict(set)
    seen_paths={}
    def visit(n, chain):
        if n.split(".")[0] in STANDARD:
            return
        if state.get(n)==2:
            return
        if state.get(n)==1:
            die("import cycle: "+" -> ".join(chain+[n]))
        if n.endswith("Preflight") or n.startswith("__") or n.endswith("CompatibilityTest"):
            die("local rehearsal-only module: "+n)
        state[n]=1
        p=modpath(n)
        alias=str(p).casefold()
        if alias in seen_paths and seen_paths[alias]!=p:
            die("case-insensitive path collision "+str(p))
        seen_paths[alias]=p
        q=locate(n,p)
        h,b,deps,st=parse(q)
        for d in deps:
            visit(d,chain+[n])
        for x in definitions(st):
            names[x].add(n)
        records[n]={"file":str(p), "sha256":h, "git_blob":b, "imports":deps}
        state[n]=2
    visit(root,[])
    if root==ROOT:
        for n in (CORE,NUMERICAL,REALIZATION,"Response.SATModel.Proper","Response.SATModel.Strict"):
            if n not in records:
                die("expected source not in final closure: "+n)
        for s in ["iidProperClauses","distinctSignedClauses","numericEnclosure"]:
            if names.get("Response.SATModel.ReleaseAudit."+s)!={ROOT}:
                die("release audit statements changed: "+s)
    if used != indices.keys():
        die("source-root list does not cover exactly the reachable imports")
    dup={k:sorted(v) for k,v in sorted(names.items()) if len(v)>1}
    if dup:
        die("apparent duplicate public names; inspect before release: "+json.dumps(dup,ensure_ascii=False)[:4000])
    info={"root":root,"topological":list(records),"modules":records}
    if audit:
        old=json.loads(audit.read_text(encoding="utf-8"))
        if old != info:
            oldmod,newmod=old["modules"],info["modules"]
            die("release index mismatch; missing="+str(sorted(oldmod.keys()-newmod.keys()))+
                " additional="+str(sorted(newmod.keys()-oldmod.keys()))+
                " changed="+str(sorted(k for k in oldmod.keys()&newmod.keys() if oldmod[k]!=newmod[k]))+
                " root/order match="+str(old.get("root")==root and old.get("topological")==list(records)))
    return info,len(names)

def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    ap.add_argument("--root",default=ROOT)
    ap.add_argument("--generated",type=Path)
    ap.add_argument("--closure",type=Path,metavar="CLOSURE_INDEX_DIR")
    ap.add_argument("--pins",type=Path,action="append",default=[],metavar="MODULE-GITBLOB.tsv")
    modes=ap.add_mutually_exclusive_group(required=True)
    modes.add_argument("--make-index",type=Path)
    modes.add_argument("--index",type=Path)
    ns=ap.parse_args()
    src=ns.source.resolve()
    if not src.is_dir() or ns.source.is_symlink():
        die("use a real flat source directory")
    info,names=check(src,ns.root,ns.index,ns.generated)
    if ns.closure is not None or ns.root == ROOT:
        frozen={}
        for part in sorted((ns.closure or HERE).glob("closure-*.tsv")):
            for row in part.read_text(encoding="utf-8").splitlines():
                if not row or row.startswith("#"): continue
                name,h,lane,imports=row.split("\t")
                if not re.fullmatch("[0-9a-f]{40}",h) or name in frozen:
                    die("unfrozen or duplicate source in closure index: "+name)
                frozen[name]=(h,imports.split(",") if imports else [])
        result={n:(m["git_blob"],m["imports"]) for n,m in info["modules"].items()}
        if list(frozen)!=info["topological"] or frozen!=result:
            miss=sorted(frozen.keys()-result.keys())
            more=sorted(result.keys()-frozen.keys())
            diff=sorted(k for k in frozen.keys()&result.keys() if frozen[k]!=result[k])
            die(f"independent closure mismatch: missing {miss}; unexpected {more}; bytes/imports {diff}")
    for pins in ns.pins:
        for row in pins.read_text(encoding="utf-8").splitlines():
            if not row or row.startswith("#"):
                continue
            name, blob = row.split("\t")[:2]
            module = info["modules"].get(name)
            if module is None or module["git_blob"] != blob:
                die("pinned source absent or wrong: "+name+" ("+str(pins)+")")
    if ns.make_index:
        with ns.make_index.open("x",encoding="utf-8") as f:
            json.dump(info,f,indent=1,ensure_ascii=False)
            f.write("\n")
    print("STATIC PASS:",len(info["topological"]),"source modules;",names,"public declaration names;",ns.root)
    print("No Lean compilation was run.")

if __name__=="__main__":
    main()

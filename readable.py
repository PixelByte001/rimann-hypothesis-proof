#!/usr/bin/env python3
"""Fold an exact translation (from proof_english.py 'show') into a proof outline.

Usage:  python readable.py 1.txt 1.readable.txt

Fixed rules only. All arguments are kept, including ones Lean usually hides.
Universe levels are omitted. The exact file remains the authority.
"""
import sys

import export_english as X
import proof_english  # noqa: F401  (registers the proof, axiom and opaque templates)

sys.setrecursionlimit(20000)
HEADS = {"thmproof": "THEOREM", "thm": "THEOREM", "def": "DEFINITION",
         "axiom": "AXIOM", "opaque": "OPAQUE CONSTANT"}
PREFIX = {"str": "Name ", "num": "Name ", "succ": "Level ", "max": "Level ", "imax": "Level ",
          "param": "Level "}
WIDTH, MAX_LINES, MAX_DEPTH = 90, 200000, 400


def load(path):
    exprs, decl = {}, None
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if line.startswith("CONSTANTS USED"):
                break
            if not line:
                continue
            for tag in X.T:
                if not line.startswith(HEADS.get(tag, PREFIX.get(tag, "Expression "))):
                    continue
                try:
                    values = X.parse(tag, line)
                except ValueError:
                    continue
                if tag in HEADS:
                    decl = (tag, values)
                elif tag not in PREFIX:
                    exprs[values["i"]] = (tag, values)
                break
            else:
                sys.exit(f"STOPPED: unrecognised line: {line[:100]}")
    if not decl:
        sys.exit("STOPPED: no declaration found")
    return exprs, decl


class Renderer:
    def __init__(self, exprs):
        self.e, self.count, self.lines = exprs, 0, []

    def uses(self, i, depth, memo):
        """Does expression i refer to the variable bound 'depth' binders outside it?"""
        if (i, depth) not in memo:
            tag, v = self.e[i]
            if tag == "bvar":
                result = v["a"] == depth
            else:
                result = any(self.uses(v[k], depth + (k == "body" and tag in ("lam", "forallE", "letE")), memo)
                             for k in ("fn", "arg", "type", "value", "body", "struct") if k in v)
            memo[(i, depth)] = result
        return memo[(i, depth)]

    def fresh(self, label):
        self.count += 1
        base = "h" if "._@" in label or label == "_" else label
        return f"{base}_{self.count}"

    def spine(self, i):
        args = []
        while self.e[i][0] == "app":
            args.append(self.e[i][1]["arg"])
            i = self.e[i][1]["fn"]
        return i, args[::-1]

    def inline(self, i, env, depth=0, budget=None):
        """One-line form, or None if it would be too long."""
        budget = WIDTH if budget is None else budget
        if budget <= 0 or depth > 60:
            return None
        tag, v = self.e[i]
        if tag == "bvar":
            if v["a"] >= len(env):
                return f"(outer variable {v['a']})"
            return env[-1 - v["a"]]
        if tag == "const":
            return v["label"]
        if tag == "natVal":
            return v["a"]
        if tag == "strVal":
            return repr(v["a"])
        if tag == "sort":
            return "Sort"
        if tag == "proj":
            s = self.inline(v["struct"], env, depth + 1, budget)
            return None if s is None else f"field {v['idx']} of {v['label']} ({s})"
        if tag == "app":
            head, args = self.spine(i)
            parts = []
            for n, a in enumerate([head] + args):
                s = self.inline(a, env, depth + 1, budget - sum(map(len, parts)))
                if s is None:
                    return None
                if self.e[a][0] in ("lam", "forallE", "letE") or (n and self.e[a][0] in ("app", "proj")):
                    s = f"({s})"
                parts.append(s)
            text = " ".join(parts)
        else:
            count = self.count
            name = self.fresh(v["label"])
            kind = self.inline(v["type"], env, depth + 1, budget)
            body = self.inline(v["body"], env + [name], depth + 1, budget)
            value = self.inline(v["value"], env, depth + 1, budget) if tag == "letE" else ""
            if None in (kind, body, value):
                self.count = count
                return None
            if tag == "lam":
                text = f"fun ({name} : {kind}) => {body}"
            elif tag == "forallE":
                text = f"for every ({name} : {kind}), {body}" if self.uses(v["body"], 0, {}) else \
                    f"({kind}) → {body}"
            else:
                text = f"let {name} : {kind} := {value}; {body}"
        return text if len(text) <= budget else None

    def emit(self, indent, text):
        self.lines.append("  " * indent + text)
        if len(self.lines) > MAX_LINES:
            sys.exit("STOPPED: outline too large; use the exact file")

    def block(self, title, i, env, indent, proof):
        if indent > MAX_DEPTH:
            sys.exit("STOPPED: nesting too deep; use the exact file")
        short = self.inline(i, env)
        tag, v = self.e[i]
        if short is not None and not (proof and tag in ("lam", "letE")):
            self.emit(indent, f"{title}{short}")
            return
        if title:
            self.emit(indent, title.rstrip())
            indent += 1
        if tag in ("lam", "forallE"):
            name = self.fresh(v["label"])
            word = "Take" if tag == "lam" else ("For every" if self.uses(v["body"], 0, {}) else "Given")
            self.block(f"{word} {name} : ", v["type"], env, indent, False)
            self.block("", v["body"], env + [name], indent, proof)
        elif tag == "letE":
            name = self.fresh(v["label"])
            self.block(f"Let {name} : ", v["type"], env, indent, False)
            self.block(f"defined as: ", v["value"], env, indent + 1, proof)
            self.block("", v["body"], env + [name], indent, proof)
        elif tag == "app":
            head, args = self.spine(i)
            self.block("Apply: " if proof else "Application of: ", head, env, indent, False)
            for n, a in enumerate(args, 1):
                self.block(f"argument {n}: ", a, env, indent + 1, proof)
        elif tag == "proj":
            self.block(f"Field {v['idx']} of {v['label']} applied to: ", v["struct"], env, indent, proof)
        else:
            self.emit(indent, self.inline(i, env, budget=10**9))


def main(source, target):
    exprs, (tag, d) = load(source)
    r = Renderer(exprs)
    r.emit(0, f"{HEADS[tag]} {d['label']}")
    r.emit(0, "")
    r.block("Statement: ", d["type"], [], 0, False)
    if "value" in d:
        r.emit(0, "")
        r.block("Proof: " if tag == "thmproof" else "Value: ", d["value"], [], 0, tag == "thmproof")
    with open(target, "w", encoding="utf-8") as f:
        f.write("\n".join(r.lines) + "\n")
    print(f"Wrote {len(r.lines)} lines to {target}")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    main(*sys.argv[1:])

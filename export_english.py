#!/usr/bin/env python3
"""Translate a theorem statement or a definition from a lean4export NDJSON file (format 3.x).

Usage:  python export_english.py challenge.ndjson riemannHypothesis out.txt

Writes every name, level and expression that the statement is built from.
It does not expand the definitions of the constants used, or translate proofs.
Every sentence is read back and compared; any problem stops the run.
Needs exact_english.py in the same folder.
"""
import json
import os
import sys

from exact_english import canonical, decoder, pieces

T = {
    "str": "Name {i} is name {pre} extended with the text {s}; in full {label}.",
    "num": "Name {i} is name {pre} extended with the number {n}; in full {label}.",
    "succ": "Level {i} is the successor of level {a}.",
    "max": "Level {i} is the maximum of level {a} and level {b}.",
    "imax": "Level {i} is the impredicative maximum of level {a} and level {b}.",
    "param": "Level {i} is the universe parameter {label} (name {a}).",
    "bvar": "Expression {i} is the bound variable with index {a}.",
    "sort": "Expression {i} is the sort at level {a}.",
    "const": "Expression {i} is the constant {label} (name {a}) at levels {us}.",
    "app": "Expression {i} is expression {fn} applied to expression {arg}.",
    "lam": "Expression {i} is a function of variable {label} (name {name}, binder {binderInfo}) of type expression {type}, returning expression {body}.",
    "forallE": "Expression {i} is the 'for every' type over variable {label} (name {name}, binder {binderInfo}) of type expression {type}, with expression {body}.",
    "letE": "Expression {i} is expression {body} where {label} (name {name}) of type expression {type} stands for expression {value} (non-dependent: {nondep}).",
    "proj": "Expression {i} is field {idx} of expression {struct}, in structure {label} (name {typeName}).",
    "natVal": "Expression {i} is the natural number written {a}.",
    "strVal": "Expression {i} is the text {a}.",
    "thm": "THEOREM {label} (name {name}), with universe parameter names {levelParams}, states expression {type}.",
    "def": "DEFINITION {label} (name {name}), with universe parameter names {levelParams}, has type expression {type} and is defined as expression {value}.",
}
INDEX = {"str": "in", "num": "in", "succ": "il", "max": "il", "imax": "il", "param": "il"}
NESTED = ("const", "app", "lam", "forallE", "letE", "proj")


def tag_of(record):
    tags = [k for k in record if k not in ("in", "il", "ie")]
    if len(tags) != 1:
        raise ValueError(f"unrecognised record: {list(record)}")
    return tags[0]


def fields_of(tag, body, index):
    if tag in ("str", "num"):
        key = "str" if tag == "str" else "i"
        return {"i": index, "pre": body["pre"], "s" if tag == "str" else "n": body[key]}
    if tag in ("max", "imax"):
        a, b = body
        return {"i": index, "a": a, "b": b}
    if tag in NESTED:
        return {"i": index, **({"a": body["name"], "us": body["us"]} if tag == "const" else body)}
    return {"i": index, "a": body}


def render(tag, values):
    return "".join(lit + (json.dumps(values[f], ensure_ascii=False) if f else "")
                   for lit, f in pieces(T[tag]))


def parse(tag, sentence):
    values, pos = {}, 0
    for lit, field in pieces(T[tag]):
        if not sentence.startswith(lit, pos):
            raise ValueError("sentence does not match template")
        pos += len(lit)
        if field:
            values[field], pos = decoder.raw_decode(sentence, pos)
    if pos != len(sentence):
        raise ValueError("extra text")
    return values


def checked(tag, values):
    sentence = render(tag, values)
    if canonical(parse(tag, sentence)) != canonical(values):
        raise ValueError("read-back differs")
    return sentence


def load(path):
    tables = {"in": {}, "il": {0: None}, "ie": {}}
    theorems = {}
    labels = {0: ""}
    with open(path, encoding="utf-8") as f:
        meta = decoder.decode(f.readline())
        version = meta["meta"]["format"]["version"]
        if version.split(".")[0] != "3":
            sys.exit(f"STOPPED: unsupported export format {version}")
        for number, line in enumerate(f, 2):
            r = decoder.decode(line)
            kind = next((k for k in ("in", "il", "ie") if k in r), None)
            if kind:
                i = r[kind]
                if i in tables[kind] or (kind == "in" and i == 0):
                    sys.exit(f"STOPPED: index defined twice at line {number}")
                tables[kind][i] = line
                if kind == "in":
                    tag = tag_of(r)
                    part = str(r[tag]["str" if tag == "str" else "i"])
                    prefix = labels[r[tag]["pre"]]
                    labels[i] = f"{prefix}.{part}" if prefix else part
            elif "thm" in r or "def" in r:
                k = "thm" if "thm" in r else "def"
                theorems.setdefault(labels[r[k]["name"]], []).append((k, r[k]))
    return tables, labels, theorems


def translate(path, wanted, target):
    tables, labels, theorems = load(path)
    found = theorems.get(wanted, [])
    if len(found) != 1:
        close = [n for n in theorems if wanted.lower() in n.lower()][:20]
        sys.exit(f"STOPPED: {len(found)} theorems or definitions called {wanted}. Similar: {close}")
    what, theorem = found[0]
    todo = [("ie", theorem["type"]), ("in", theorem["name"])]
    todo += [("in", n) for n in theorem["levelParams"]]
    if what == "def":
        todo.append(("ie", theorem["value"]))
    used, constants = {}, set()
    while todo:
        kind, i = todo.pop()
        if (kind, i) in used or (i == 0 and kind in ("in", "il")):
            continue
        r = decoder.decode(tables[kind][i])
        tag = tag_of(r)
        if tag not in T or INDEX.get(tag, "ie") != kind:
            sys.exit(f"STOPPED: unsupported record type {tag}")
        v = fields_of(tag, r[tag], i)
        if tag in ("str", "num"):
            todo.append(("in", v["pre"]))
            v["label"] = labels[i]
        elif tag in ("succ", "max", "imax"):
            todo += [("il", v[k]) for k in ("a", "b") if k in v]
        elif tag == "param":
            todo.append(("in", v["a"]))
            v["label"] = labels[v["a"]]
        elif tag == "sort":
            todo.append(("il", v["a"]))
        elif tag in NESTED:
            name = v["a"] if tag == "const" else v.get("typeName", v.get("name"))
            if name is not None:
                todo.append(("in", name))
                v["label"] = labels[name]
            if tag == "const":
                constants.add(labels[name])
                todo += [("il", u) for u in v["us"]]
            todo += [("ie", v[k]) for k in ("fn", "arg", "type", "value", "body", "struct") if k in v]
            if tag == "proj":
                constants.add(labels[name])
        used[(kind, i)] = checked(tag, v)
    values = {"label": wanted, "name": theorem["name"],
              "levelParams": theorem["levelParams"], "type": theorem["type"]}
    if what == "def":
        values["value"] = theorem["value"]
    head = checked(what, values)
    order = {"in": 0, "il": 1, "ie": 2}
    with open(target, "w", encoding="utf-8") as out:
        for key in sorted(used, key=lambda k: (order[k[0]], k[1])):
            out.write(used[key] + "\n")
        out.write(head + "\n")
        out.write("Constants used but NOT expanded here: " + ", ".join(sorted(constants)) + "\n")
    print(f"Wrote {len(used)} verified sentences plus the declaration to {os.path.abspath(target)}")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("Usage: python export_english.py file.ndjson THEOREM out.txt")
    translate(*sys.argv[1:])

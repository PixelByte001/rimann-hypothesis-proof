#!/usr/bin/env python3
"""Lossless translation of exported Lean terms into numbered English sentences.

Usage:  python exact_english.py proof.jsonl proof.txt

Every sentence is read back and compared with its source record. Any mismatch,
unknown record or missing reference stops the run, and no output file is left.
"""
import json
import os
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

TEMPLATES = {
    "bvar": "Item {id} is the bound variable with index {index}.",
    "sort": "Item {id} is the sort at universe level {level}.",
    "const": "Item {id} is the constant {name} at universe levels {levels}.",
    "app": "Item {id} is item {fn} applied to item {arg}.",
    "lam": "Item {id} is the function taking the {binder} variable {var} of type item {type} and returning item {body}.",
    "forall": "Item {id} is the type 'for every {binder} variable {var} of type item {type}, item {body}'.",
    "let": "Item {id} is item {body}, where {var} of type item {type} stands for item {value} (non-dependent: {nondep}).",
    "nat": "Item {id} is the natural number {value}.",
    "str": "Item {id} is the text {value}.",
    "proj": "Item {id} is field number {index} of item {of}, viewed as the structure {struct}.",
    "decl": "DECLARATION: the {kind} {name}, with universe parameters {params}, has type item {type} and value item {value}.",
}
REFERENCES = {"app": ("fn", "arg"), "lam": ("type", "body"), "forall": ("type", "body"),
              "let": ("type", "value", "body"), "proj": ("of",), "decl": ("type", "value")}
BINDERS = ("explicit", "implicit", "strict implicit", "instance")
KINDS = ("theorem", "definition", "opaque constant", "axiom", "inductive type",
         "constructor", "recursor", "quotient primitive")
HAS_VALUE = ("theorem", "definition", "opaque constant")


def unique_keys(pairs):
    if len(dict(pairs)) != len(pairs):
        raise ValueError("duplicate field")
    return dict(pairs)


def natural(x):
    return type(x) is int and x >= 0


def is_name(x):
    return type(x) is list and all(type(p) is str or natural(p) for p in x)


def is_level(x):
    if type(x) is not list or not x:
        return False
    tag, args = x[0], x[1:]
    if tag == "zero":
        return not args
    if tag == "succ":
        return len(args) == 1 and is_level(args[0])
    if tag in ("max", "imax"):
        return len(args) == 2 and all(map(is_level, args))
    return tag == "param" and len(args) == 1 and is_name(args[0])


CHECKS = {
    "id": natural, "index": natural, "level": is_level, "name": is_name,
    "var": is_name, "struct": is_name,
    "levels": lambda x: type(x) is list and all(map(is_level, x)),
    "params": lambda x: type(x) is list and all(map(is_name, x)),
    "binder": lambda x: x in BINDERS, "kind": lambda x: x in KINDS,
    "nondep": lambda x: type(x) is bool,
}


def validate(record):
    kind = record["k"]
    fields = {f for _, f in pieces(TEMPLATES[kind]) if f}
    if set(record) != fields | {"k"}:
        raise ValueError("missing or extra field")
    for field in fields:
        check = CHECKS.get(field)
        if field == "value":
            check = {"nat": natural, "str": lambda x: type(x) is str}.get(kind)
        if check and not check(record[field]):
            raise ValueError(f"invalid '{field}'")
    if kind == "decl" and (record["value"] is not None) != (record["kind"] in HAS_VALUE):
        raise ValueError("declaration value is missing or unexpected")


def key_of(name):
    return json.dumps(name)


decoder = json.JSONDecoder(object_pairs_hook=unique_keys)


def pieces(template):
    """Split a template into (literal text, following field or None)."""
    out, rest = [], template
    while "{" in rest:
        literal, rest = rest.split("{", 1)
        field, rest = rest.split("}", 1)
        out.append((literal, field))
    out.append((rest, None))
    return out


def write(record):
    return "".join(
        literal + (json.dumps(record[field], ensure_ascii=False) if field else "")
        for literal, field in pieces(TEMPLATES[record["k"]]))


def read(sentence, kind):
    record, pos = {"k": kind}, 0
    for literal, field in pieces(TEMPLATES[kind]):
        if not sentence.startswith(literal, pos):
            raise ValueError("sentence does not match its template")
        pos += len(literal)
        if field:
            record[field], pos = decoder.raw_decode(sentence, pos)
    if pos != len(sentence):
        raise ValueError("unexpected text after sentence")
    return record


def canonical(record):
    return json.dumps(record, sort_keys=True)


def verify_file(source, written):
    """Second pass: read the saved English from disk and compare with the source."""
    with open(source, encoding="utf-8") as src, open(written, encoding="utf-8") as eng:
        for line in src:
            record = decoder.decode(line.rstrip("\n"))
            sentence = eng.readline()
            if not sentence.endswith("\n") or canonical(read(sentence[:-1], record["k"])) != canonical(record):
                sys.exit("STOPPED: saved file differs from the source")
        if eng.read():
            sys.exit("STOPPED: saved file has extra text")


def translate(source, target):
    partial = target + ".partial"
    items = declarations = 0
    declared, needed = set(), set()
    try:
        with open(source, encoding="utf-8") as src, open(partial, "w", encoding="utf-8") as out:
            for number, line in enumerate(src, 1):
                try:
                    record = decoder.decode(line.rstrip("\n"))
                    kind = record["k"]
                    validate(record)
                    for key in REFERENCES.get(kind, ()):
                        ref = record[key]
                        if ref is None and kind == "decl" and key == "value":
                            continue
                        if type(ref) is not int or not 0 <= ref < items:
                            raise ValueError(f"reference '{key}' points to a missing item")
                    if kind == "decl":
                        declarations += 1
                        if key_of(record["name"]) in declared:
                            raise ValueError("declaration appears twice")
                        declared.add(key_of(record["name"]))
                    else:
                        if record["id"] != items:
                            raise ValueError("items are out of order")
                        items += 1
                        if kind in ("const", "proj"):
                            needed.add(key_of(record["name" if kind == "const" else "struct"]))
                        if kind in ("nat", "str"):
                            needed.add(key_of(["Nat" if kind == "nat" else "String"]))
                    sentence = write(record)
                    if canonical(read(sentence, kind)) != canonical(record):
                        raise ValueError("read-back differs from the source")
                except (ValueError, KeyError, TypeError) as error:
                    sys.exit(f"STOPPED at line {number}: {error}")
                out.write(sentence + "\n")
        if not declarations:
            sys.exit("STOPPED: no declarations found")
        if needed - declared:
            sys.exit(f"STOPPED: missing declarations: {sorted(needed - declared)[:5]}")
        verify_file(source, partial)
        os.replace(partial, target)
    finally:
        if os.path.exists(partial):
            os.remove(partial)
    print(f"Verified {items} items and {declarations} declarations.")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("Usage: python exact_english.py proof.jsonl proof.txt")
    translate(sys.argv[1], sys.argv[2])

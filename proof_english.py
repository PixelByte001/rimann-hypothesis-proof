#!/usr/bin/env python3
"""Low-memory translator for lean4export NDJSON (format 3.x), statements AND proofs.

  python proof_english.py index  readable-solution.ndjson  rh.db     (once)
  python proof_english.py show   rh.db  riemannHypothesis  out.txt   (any time)

Needs exact_english.py and export_english.py in the same folder.
'show' translates one declaration and lists the constants it uses, so you can
open them one by one. Each sentence is read back and compared.
"""
import json
import os
import sqlite3
import sys
from functools import lru_cache

import export_english as X
from exact_english import decoder

X.T["thmproof"] = ("THEOREM {label} (name {name}), with universe parameter names {levelParams}, "
                   "states expression {type} and is proved by expression {value}.")
X.T["axiom"] = ("AXIOM {label} (name {name}), with universe parameter names {levelParams}, "
                "states expression {type}.")
DECLS = ("thm", "def", "axiom", "opaque")
X.T["opaque"] = ("OPAQUE CONSTANT {label} (name {name}), with universe parameter names {levelParams}, "
                 "has type expression {type} and value expression {value}.")


def connect(path):
    db = sqlite3.connect(path)
    db.execute("PRAGMA cache_size=-100000")   # about 100 MB
    db.execute("PRAGMA temp_store=FILE")
    return db


def build(source, target):
    if os.path.exists(target):
        sys.exit(f"STOPPED: {target} already exists")
    partial = target + ".partial"
    if os.path.exists(partial):
        os.remove(partial)
    db = connect(partial)
    db.execute("PRAGMA journal_mode=OFF")
    db.execute("PRAGMA synchronous=OFF")
    for t in ("n", "l", "e"):
        db.execute(f"CREATE TABLE {t} (i INTEGER PRIMARY KEY, line TEXT, label TEXT)")
    db.execute("CREATE TABLE d (label TEXT, kind TEXT, body TEXT)")

    @lru_cache(maxsize=100000)
    def label(i):
        if i == 0:
            return ""
        row = db.execute("SELECT label FROM n WHERE i=?", (i,)).fetchone()
        if not row:
            raise ValueError(f"name {i} used before definition")
        return row[0]

    with open(source, encoding="utf-8") as f:
        version = decoder.decode(f.readline())["meta"]["format"]["version"]
        if version.split(".")[0] != "3":
            sys.exit(f"STOPPED: unsupported export format {version}")
        for number, line in enumerate(f, 2):
            try:
                r = decoder.decode(line)
                if "in" in r:
                    tag = X.tag_of(r)
                    part = str(r[tag]["str" if tag == "str" else "i"])
                    prefix = label(r[tag]["pre"])
                    full = f"{prefix}.{part}" if prefix else part
                    if r["in"] == 0:
                        raise ValueError("name 0 redefined")
                    db.execute("INSERT INTO n VALUES (?,?,?)", (r["in"], line, full))
                elif "il" in r:
                    db.execute("INSERT INTO l VALUES (?,?,NULL)", (r["il"], line))
                elif "ie" in r:
                    db.execute("INSERT INTO e VALUES (?,?,NULL)", (r["ie"], line))
                else:
                    for kind in DECLS:
                        if kind in r:
                            db.execute("INSERT INTO d VALUES (?,?,?)",
                                       (label(r[kind]["name"]), kind, json.dumps(r[kind])))
            except (ValueError, KeyError, TypeError, sqlite3.Error) as error:
                sys.exit(f"STOPPED at line {number}: {error}")
            if number % 500000 == 0:
                db.commit()
                print(f"{number:,} lines indexed", flush=True)
    db.execute("CREATE INDEX d_label ON d(label)")
    db.commit()
    db.close()
    os.replace(partial, target)
    print("Index complete.")


def show(path, wanted, target):
    if not os.path.exists(path):
        sys.exit("STOPPED: index file not found")
    db = connect(path)
    found = db.execute("SELECT kind, body FROM d WHERE label=?", (wanted,)).fetchall()
    if len(found) != 1:
        close = [r[0] for r in db.execute(
            "SELECT label FROM d WHERE instr(label, ?) LIMIT 20", (wanted,))]
        sys.exit(f"STOPPED: {len(found)} matches for {wanted}. Similar: {close}\n"
                 "(Inductive types, constructors and recursors are not supported yet.)")
    kind, body = found[0][0], json.loads(found[0][1])
    db.execute("CREATE TEMP TABLE seen (k INTEGER, i INTEGER, done INTEGER, PRIMARY KEY (k, i))")
    db.execute("CREATE INDEX temp.pending ON seen(done)")
    db.execute("CREATE TEMP TABLE c (label TEXT PRIMARY KEY)")
    TABLE = {"in": (0, "n"), "il": (1, "l"), "ie": (2, "e")}

    def need(space, i):
        if not (i == 0 and space in ("in", "il")):
            db.execute("INSERT OR IGNORE INTO seen VALUES (?,?,0)", (TABLE[space][0], i))

    def label(i):
        return "" if i == 0 else db.execute("SELECT label FROM n WHERE i=?", (i,)).fetchone()[0]

    need("in", body["name"])
    for n in body["levelParams"]:
        need("in", n)
    need("ie", body["type"])
    if "value" in body:
        need("ie", body["value"])

    partial = target + ".partial"
    count = 0
    with open(partial, "w", encoding="utf-8") as out:
        # Pass 1: find everything needed. Pass 2: write it in index order.
        while True:
            batch = db.execute("SELECT k, i FROM seen WHERE done=0 LIMIT 1000").fetchall()
            if not batch:
                break
            for k, i in batch:
                db.execute("UPDATE seen SET done=1 WHERE k=? AND i=?", (k, i))
                tag, v = sentence_values(db, k, i, label)
                if tag in ("str", "num"):
                    need("in", v["pre"])
                elif tag in ("succ", "max", "imax"):
                    for key in ("a", "b"):
                        if key in v:
                            need("il", v[key])
                elif tag == "param":
                    need("in", v["a"])
                elif tag == "sort":
                    need("il", v["a"])
                elif tag == "const":
                    need("in", v["a"])
                    for u in v["us"]:
                        need("il", u)
                    db.execute("INSERT OR IGNORE INTO c VALUES (?)", (v["label"],))
                elif tag in X.NESTED:
                    for key in ("name", "typeName"):
                        if key in v:
                            need("in", v[key])
                    for key in ("fn", "arg", "type", "value", "body", "struct"):
                        if key in v:
                            need("ie", v[key])
                    if tag == "proj":
                        db.execute("INSERT OR IGNORE INTO c VALUES (?)", (v["label"],))
        for k, i in db.execute("SELECT k, i FROM seen ORDER BY k, i"):
            tag, v = sentence_values(db, k, i, label)
            out.write(X.checked(tag, v) + "\n")
            count += 1
        head = "thmproof" if kind == "thm" else kind
        values = {"label": wanted, "name": body["name"], "levelParams": body["levelParams"],
                  "type": body["type"]}
        if "{value}" in X.T[head]:
            values["value"] = body["value"]
        out.write(X.checked(head, values) + "\n")
        out.write("\nCONSTANTS USED (open each with 'show'):\n")
        for (name,) in db.execute("SELECT label FROM c ORDER BY label"):
            out.write("  " + name + "\n")
    os.replace(partial, target)
    print(f"Wrote {count:,} verified sentences plus the declaration to {target}")


def sentence_values(db, k, i, label):
    space, table = (("in", "n"), ("il", "l"), ("ie", "e"))[k]
    row = db.execute(f"SELECT line FROM {table} WHERE i=?", (i,)).fetchone()
    if not row:
        sys.exit(f"STOPPED: missing {space} {i}")
    r = decoder.decode(row[0])
    tag = X.tag_of(r)
    if tag not in X.T or X.INDEX.get(tag, "ie") != space:
        sys.exit(f"STOPPED: unsupported record type {tag}")
    v = X.fields_of(tag, r[tag], i)
    if tag in ("str", "num"):
        v["label"] = label(i)
    elif tag in ("param", "const"):
        v["label"] = label(v["a"])
    elif tag in X.NESTED:
        for key in ("name", "typeName"):
            if key in v:
                v["label"] = label(v[key])
    return tag, v


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "index":
        build(sys.argv[2], sys.argv[3])
    elif len(sys.argv) == 5 and sys.argv[1] == "show":
        show(*sys.argv[2:])
    else:
        sys.exit(__doc__)

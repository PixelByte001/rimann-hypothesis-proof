#!/usr/bin/env python3
"""Follow a theorem's dependencies automatically, in resumable batches.

  python crawl.py rh.db riemannHypothesis state out --minutes 240

state/  remembers what is finished and what is waiting.
out/    receives this batch: N.exact.txt.gz, N.readable.txt.gz, index.tsv
Names starting with "New." are translated first.
"""
import argparse
import contextlib
import gzip
import io
import os
import shutil
import subprocess
import sys
import time

import proof_english

HERE = os.path.dirname(os.path.abspath(__file__))


def read_lines(path):
    if not os.path.exists(path):
        return []
    with open(path, encoding="utf-8") as f:
        return [x for x in f.read().split("\n") if x]


def write_lines(path, lines):
    with open(path + ".tmp", "w", encoding="utf-8") as f:
        f.write("".join(x + "\n" for x in lines))
    os.replace(path + ".tmp", path)


def pack(path):
    with open(path, "rb") as src, gzip.open(path + ".gz", "wb") as dst:
        shutil.copyfileobj(src, dst)
    os.remove(path)
    return os.path.getsize(path + ".gz")


def constants(path):
    found, inside = [], False
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if line.startswith("CONSTANTS USED"):
                inside = True
            elif inside and line.startswith("  "):
                found.append(line[2:])
    return found


def main():
    p = argparse.ArgumentParser()
    p.add_argument("db")
    p.add_argument("root")
    p.add_argument("state")
    p.add_argument("out")
    p.add_argument("--minutes", type=float, default=240)
    p.add_argument("--max-mb", type=float, default=1000)
    a = p.parse_args()
    os.makedirs(a.state, exist_ok=True)
    os.makedirs(a.out, exist_ok=True)
    done_file, queue_file = os.path.join(a.state, "done.tsv"), os.path.join(a.state, "queue.txt")
    done = read_lines(done_file)
    finished = {x.split("\t")[1] for x in done}
    queue = read_lines(queue_file) if os.path.exists(queue_file) else [a.root]
    first = [n for n in queue if n.startswith("New.")]
    other = [n for n in queue if not n.startswith("New.")]
    queued = set(queue)
    batch, size, start = [], 0, time.time()

    def save():
        write_lines(done_file, done)
        write_lines(queue_file, first[::1] + other)
        write_lines(os.path.join(a.out, "index.tsv"), batch)

    while (first or other) and time.time() - start < a.minutes * 60 and size < a.max_mb * 1e6:
        source = first if first else other
        name = source.pop()
        if name in finished:
            continue
        number = len(done) + 1
        exact = os.path.join(a.out, f"{number}.exact.txt")
        plain = os.path.join(a.out, f"{number}.readable.txt")
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                proof_english.show(a.db, name, exact)
        except (SystemExit, Exception) as error:
            status = "NOT TRANSLATED: " + " ".join(str(error).split())[:300]
            for leftover in (exact, exact + ".partial"):
                if os.path.exists(leftover):
                    os.remove(leftover)
        else:
            for c in constants(exact):
                if c not in finished and c not in queued:
                    queued.add(c)
                    (first if c.startswith("New.") else other).append(c)
            try:
                r = subprocess.run([sys.executable, os.path.join(HERE, "readable.py"), exact, plain],
                                   capture_output=True, text=True, timeout=180)
                status = "exact and readable" if r.returncode == 0 else "exact only"
            except subprocess.TimeoutExpired:
                status = "exact only (outline timed out)"
            if status != "exact and readable" and os.path.exists(plain):
                os.remove(plain)
            size += pack(exact)
            if os.path.exists(plain):
                size += pack(plain)
        finished.add(name)
        row = f"{number}\t{name}\t{status}"
        done.append(row)
        batch.append(row)
        if len(batch) % 50 == 0:
            save()
            print(f"{len(done)} finished, {len(first) + len(other)} waiting", flush=True)
    save()
    waiting = len(first) + len(other)
    failed = sum("NOT TRANSLATED" in x for x in done)
    print(f"Batch: {len(batch)}. Total finished: {len(done)} ({failed} not translated). Waiting: {waiting}")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            f.write(f"more={'true' if waiting else 'false'}\n")


if __name__ == "__main__":
    main()
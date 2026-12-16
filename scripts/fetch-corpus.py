#!/usr/bin/env python3
"""Fetch and verify the lean-jbig2 test corpus (Plan.md section 8; docs/corpus.md).

Adapted from jpeg2000-lean@e8114f5 scripts/fetch-corpus.py; the manifest is grouped by
source here, and ZIP members can be extracted and verified.

Run from anywhere as:   python3 -I scripts/fetch-corpus.py [options]

  (no options)     download every selected manifest file missing from corpus/files/ (or
                   present with the wrong size/SHA-256), extract the listed ZIP members, then
                   verify every selected file and member.
  --check          verify only: no network, no writes; every selected file and extracted
                   member must be present and match its manifest size and SHA-256.  Exit
                   status 1 and a list of failures otherwise.
  --group NAME     select a manifest group (repeatable), e.g. artifex-tests, serenity.
  --role ROLE      select files and members having ROLE (repeatable), e.g. bench.
  --only TEXT      select paths containing TEXT (repeatable).
  --root DIR       use DIR instead of corpus/files/ (e.g. to check a copy elsewhere).
  --list           print the selected entries (group, roles, size, path) and exit.

Python standard library only.  Paths resolve relative to this script's parent directory,
not the current directory.  Downloads go to a temporary name next to the target, are
checked for size and SHA-256, and only then renamed into place; a mismatching download is
deleted and reported.  ZIP members are read with zipfile from an archive that has itself
passed its SHA-256 check, only when the manifest gives them an `extract_to` path, and are
verified the same way.  Downloaded bytes are only hashed or unzipped, never parsed further
or executed.  A group whose status is not "available" (a source that could not be fetched)
is reported on every run, never skipped silently; it is not a failure.  urllib honours
HTTPS_PROXY / https_proxy.
"""
import argparse
import hashlib
import json
import os
import sys
import time
import urllib.error
import urllib.request
import zipfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST = os.path.join(REPO, "corpus", "manifest.json")
DEFAULT_ROOT = os.path.join(REPO, "corpus", "files")
USER_AGENT = "lean-jbig2-corpus-fetch/0.1"
GITHUB_PREFIX = "https://raw.githubusercontent.com/"
ITU_EDITION = "T-REC-T.88-201808-I"
ITU_URL = ("https://www.itu.int/rec/dologin_pub.asp?id=" + ITU_EDITION
           + "%21%21SOFT-ZST-E&lang=e&type=items")
FILE_FIELDS = ("path", "url", "sha256", "size", "licence", "roles")
MEMBER_FIELDS = ("name", "size", "sha256")


class OversizeError(Exception):
    """The server sent more bytes than the manifest size."""


def sha256_of(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def safe_rel(rel):
    """Reject absolute paths, backslashes and empty/'.'/'..' components."""
    parts = rel.split("/")
    if rel.startswith("/") or "\\" in rel or any(p in ("", ".", "..") for p in parts):
        raise ValueError("unsafe path in manifest: %r" % rel)
    return parts


def local_path(root, rel):
    return os.path.join(root, *safe_rel(rel))


def allowed_url(url):
    return url.startswith(GITHUB_PREFIX) or url == ITU_URL


def archive_members(entry):
    """Visit all listed members, including those in nested archives."""
    for member in entry.get("members", []):
        yield member
        yield from archive_members(member)


def selected_members(entry, parent, selected):
    """Include every enclosing ZIP before any selected descendant."""
    for member in entry.get("members", []):
        path = member.get("extract_to")
        if path is None:
            continue
        children = list(selected_members(member, path, selected))
        if children or selected(path, member.get("roles", [])):
            yield parent, member
            yield from children


def validate(manifest):
    """Schema check of the manifest; returns a list of problems (empty if fine)."""
    problems = []
    roles = set(manifest.get("roles", {}))
    seen = set()
    for gname, g in manifest.get("groups", {}).items():
        if g.get("status") not in ("available", "unavailable"):
            problems.append("group %s: status must be available or unavailable" % gname)
        if "licence" not in g:
            problems.append("group %s: no licence" % gname)
        if g.get("status") == "unavailable" and not g.get("attempts"):
            problems.append("group %s: unavailable without recorded attempts" % gname)
        for e in g.get("files", []):
            where = "%s: %s" % (gname, e.get("path", "?"))
            for k in FILE_FIELDS:
                if k not in e or e[k] in (None, "", []):
                    problems.append("%s: missing %s" % (where, k))
            if not str(e.get("path", "")).startswith(gname + "/"):
                problems.append("%s: path must start with the group name" % where)
            url = e.get("url", "")
            if not allowed_url(url):
                problems.append("%s: URL outside allowed sources" % where)
            if gname == "t88-annex-k":
                if url != ITU_URL or e.get("edition") != ITU_EDITION:
                    problems.append("%s: expected the pinned ITU attachment" % where)
            elif not url.startswith(GITHUB_PREFIX) or not e.get("commit") or e["commit"] not in url:
                problems.append("%s: URL is not pinned to the entry's commit" % where)
            for r in e.get("roles", []):
                if r not in roles:
                    problems.append("%s: unknown role %s" % (where, r))
            members = list(archive_members(e))
            for m in members:
                if m.get("members") and "extract_to" not in m:
                    problems.append("%s: nested archive needs extract_to" % where)
                for k in MEMBER_FIELDS:
                    if k not in m:
                        problems.append("%s member %s: missing %s" % (where, m.get("name"), k))
                if "extract_to" in m:
                    if not m["extract_to"].startswith(gname + "/"):
                        problems.append("%s member %s: extract_to outside the group" % (where, m.get("name")))
                    for r in m.get("roles", []):
                        if r not in roles:
                            problems.append("%s member %s: unknown role %s" % (where, m["name"], r))
            for p in [e.get("path")] + [m.get("extract_to") for m in members]:
                if p is None:
                    continue
                try:
                    safe_rel(p)
                except ValueError as err:
                    problems.append(str(err))
                if p in seen:
                    problems.append("duplicate path %s" % p)
                seen.add(p)
    return problems


def verify(path, size, sha256):
    """None if the file matches, else a short reason."""
    if not os.path.isfile(path):
        return "missing"
    actual = os.path.getsize(path)
    if actual != size:
        return "size %d, expected %d" % (actual, size)
    digest = sha256_of(path)
    if digest != sha256:
        return "sha256 %s, expected %s" % (digest, sha256)
    return None


def download(entry, dest):
    """Download entry to dest via a temp file; returns None or an error string."""
    url = entry["url"]
    if not allowed_url(url):
        return "URL outside allowed sources: %s" % url
    os.makedirs(os.path.dirname(dest), exist_ok=True)
    tmp = dest + ".part"
    last = None
    for attempt in range(3):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=120) as r, open(tmp, "wb") as f:
                n = 0
                while True:
                    chunk = r.read(1 << 16)
                    if not chunk:
                        break
                    n += len(chunk)
                    if n > entry["size"]:
                        raise OversizeError("more than the expected %d bytes" % entry["size"])
                    f.write(chunk)
            bad = verify(tmp, entry["size"], entry["sha256"])
            if bad is not None:
                os.unlink(tmp)
                return "downloaded file rejected (%s); deleted" % bad
            os.replace(tmp, dest)
            return None
        except OversizeError as e:
            if os.path.exists(tmp):
                os.unlink(tmp)
            return "downloaded file rejected (%s); deleted" % e
        except (urllib.error.URLError, IOError, TimeoutError) as e:
            if os.path.exists(tmp):
                os.unlink(tmp)
            last = e
            code = getattr(e, "code", None)
            if code is not None and 400 <= code < 500:
                body = ""
                try:
                    body = e.read(2000).decode("utf-8", "replace").strip()
                except Exception:
                    pass
                return "HTTP %d %s" % (code, body)
            time.sleep(2 * (attempt + 1))
    return "download failed: %s" % last


def extract(archive, member, dest):
    """Extract one listed member of a verified ZIP to dest; returns None or an error string."""
    try:
        with zipfile.ZipFile(archive) as z:
            info = z.getinfo(member["name"])
            if info.file_size != member["size"]:
                return "member %s declares %d bytes, expected %d" % (member["name"], info.file_size, member["size"])
            os.makedirs(os.path.dirname(dest), exist_ok=True)
            tmp = dest + ".part"
            with z.open(info) as src, open(tmp, "wb") as f:
                n = 0
                while True:
                    chunk = src.read(1 << 16)
                    if not chunk:
                        break
                    n += len(chunk)
                    if n > member["size"]:
                        f.close()
                        os.unlink(tmp)
                        return "member %s larger than %d bytes; deleted" % (member["name"], member["size"])
                    f.write(chunk)
    except (KeyError, zipfile.BadZipFile, OSError) as e:
        return "cannot extract %s: %s" % (member["name"], e)
    bad = verify(tmp, member["size"], member["sha256"])
    if bad is not None:
        os.unlink(tmp)
        return "extracted member rejected (%s); deleted" % bad
    os.replace(tmp, dest)
    return None


def main(argv):
    ap = argparse.ArgumentParser(description="Fetch and verify the lean-jbig2 corpus.")
    ap.add_argument("--check", action="store_true", help="verify only, no network")
    ap.add_argument("--group", action="append", metavar="NAME", help="select a group (repeatable)")
    ap.add_argument("--role", action="append", metavar="ROLE", help="select by role (repeatable)")
    ap.add_argument("--only", action="append", metavar="TEXT", help="select paths containing TEXT")
    ap.add_argument("--root", metavar="DIR", help="files directory (default corpus/files)")
    ap.add_argument("--list", action="store_true", help="list selected entries and exit")
    args = ap.parse_args(argv)

    with open(MANIFEST, encoding="utf-8") as f:
        manifest = json.load(f)
    problems = validate(manifest)
    if problems:
        for p in problems:
            print("MANIFEST %s" % p)
        print("manifest invalid: %d problems" % len(problems))
        return 1
    groups = manifest["groups"]
    if args.group:
        unknown = [g for g in args.group if g not in groups]
        if unknown:
            print("unknown group(s): %s; known: %s" % (", ".join(unknown), ", ".join(groups)), file=sys.stderr)
            return 2
    if args.role:
        unknown = [r for r in args.role if r not in manifest["roles"]]
        if unknown:
            print("unknown role(s): %s; known: %s" % (", ".join(unknown), ", ".join(manifest["roles"])), file=sys.stderr)
            return 2
    root = os.path.abspath(args.root) if args.root else DEFAULT_ROOT

    def selected(path, roles):
        if args.role and not set(args.role) & set(roles):
            return False
        if args.only and not any(t in path for t in args.only):
            return False
        return True

    # files: (group, entry) selected themselves; members: (group, archive path, member) selected.
    # A selected member pulls in its archive (needed to extract it).
    files, members, unavailable = [], [], []
    for gname, g in groups.items():
        if args.group and gname not in args.group:
            continue
        if g["status"] != "available":
            unavailable.append((gname, g))
            continue
        for e in g["files"]:
            want = selected(e["path"], e["roles"])
            ms = list(selected_members(e, e["path"], selected))
            if want or ms:
                files.append((gname, e))
            members.extend((gname, parent, m) for parent, m in ms)

    for gname, g in unavailable:
        print("UNAVAILABLE group %s: %s (see corpus/manifest.json and docs/corpus.md)"
              % (gname, g["attempts"][-1]["result"]))

    if args.list:
        for gname, e in files:
            print("%-18s %-34s %10d  %s" % (gname, ",".join(e["roles"]), e["size"], e["path"]))
        for gname, parent, m in members:
            print("%-18s %-34s %10d  %s  (from %s)" % (gname, ",".join(m.get("roles", [])), m["size"],
                                                      m["extract_to"], os.path.basename(parent)))
        print("%d files, %d archive members, %d bytes"
              % (len(files), len(members), sum(e["size"] for _, e in files) + sum(m["size"] for _, _, m in members)))
        return 0
    if not files:
        print("no manifest entries selected", file=sys.stderr)
        return 2

    failures = []
    fetched = extracted = 0
    if not args.check:
        todo = []
        for _, e in files:
            dest = local_path(root, e["path"])
            bad = verify(dest, e["size"], e["sha256"])
            if bad is not None:
                if bad != "missing":
                    print("present but wrong (%s), re-fetching: %s" % (bad, e["path"]))
                    os.unlink(dest)
                todo.append(e)
        for i, e in enumerate(todo, 1):
            print("[%d/%d] fetching %s (%d bytes)" % (i, len(todo), e["path"], e["size"]), flush=True)
            err = download(e, local_path(root, e["path"]))
            if err is not None:
                failures.append((e["path"], err))
            else:
                fetched += 1
        failed = {p for p, _ in failures}
        for _, parent, m in members:
            dest = local_path(root, m["extract_to"])
            bad = verify(dest, m["size"], m["sha256"])
            if bad is None:
                continue
            if bad != "missing":
                print("present but wrong (%s), re-extracting: %s" % (bad, m["extract_to"]))
                os.unlink(dest)
            if parent in failed:
                err = "archive %s not available" % parent
            else:
                err = extract(local_path(root, parent), m, dest)
            if err is not None:
                failures.append((m["extract_to"], err))
                failed.add(m["extract_to"])
            else:
                extracted += 1

    failed = {p for p, _ in failures}
    verified = total = 0
    checks = [(e["path"], e["size"], e["sha256"]) for _, e in files]
    checks += [(m["extract_to"], m["size"], m["sha256"]) for _, _, m in members]
    for path, size, sha in checks:
        if path in failed:
            continue
        bad = verify(local_path(root, path), size, sha)
        if bad is None:
            verified += 1
            total += size
        else:
            failures.append((path, bad))

    for path, why in failures:
        print("FAIL %s: %s" % (path, why))
    mode = "check" if args.check else "fetch"
    shown = os.path.relpath(root, REPO) if root.startswith(REPO + os.sep) else root
    print("%s: %d files verified (%d bytes; %d downloaded files, %d archive members) under %s; "
          "%d fetched; %d extracted; %d failed; %d groups unavailable"
          % (mode, verified, total, len(files), len(members), shown, fetched, extracted,
             len(failures), len(unavailable)))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

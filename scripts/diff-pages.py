#!/usr/bin/env python3
"""Compare the pages of `lake exe page-dump` with jbig2dec's (task 3.10, Plan.md section 8).

For every corpus stream with a file header -- the `.jb2`/`.jbig2` files under
`corpus/files/{jbig2dec,artifex-tests,serenity,hayro-jbig2}` -- whose segment types (from
`scripts/walk-segments.py --types`, globals included) all lie in the supported set, run

  * the Lean decoder: `lake exe page-dump --hash FILE` (or `--lean-cmd`), which prints the
    jbig2dec-compatible document hash (SHA-1 over the page rasters, no headers, padding
    bits = the page's default pixel) or fails with exit 1 and the error on stderr;
  * the oracle: `scripts/decode-ref.py --oracle jbig2dec --json - FILE`.  The reference hash
    is the hash jbig2dec itself prints (`own_hash`).  decode-ref.py's own PBM hash clears
    the padding bits and it then marks a page with default pixel 1 and a width that is not
    a multiple of 8 as "failed" ("own hash ... differs from the PBM hash"); that case is
    treated as a success with jbig2dec's hash.  Any other failure (a FATAL ERROR, no pages,
    a nonzero exit) means jbig2dec fails the stream.

and compare.  Outcomes per stream: same hash; both fail; a known deviation (KNOWN below,
with its reason; when it names a stream coding the same image, our hash must equal
jbig2dec's hash of that stream); otherwise an unexplained difference.

The supported set defaults to every type the decoder supports: {0, 4, 6, 7, 16, 20, 22, 23,
36, 38, 39, 40, 42, 43, 48, 49, 50, 51, 52, 53, 62} (pattern dictionaries and halftone
regions, task 6.5; symbol dictionaries and text regions, task 5.6; generic regions,
intermediate included; refinement regions; page information, end of page / stripe / file,
profiles, code tables, extension; task 4.7). Only the colour palette (54, out of scope) is
left out. `--types N,...` adds types (for experiments).
Embedded (PDF) streams are not compared yet: `page-dump` reads files only until task 7.1.

Usage (from the repository root, stdlib only; needs `lake build page-dump` first):
    python3 -I scripts/diff-pages.py [--lean-cmd CMD] [--types N,N,...] [--only SUBSTR]
                                     [-j JOBS] [-v]
Exit 0 iff no unexplained difference (also when jbig2dec or the corpus is missing: the
comparison is then skipped with a message); 1 otherwise; 2 on a usage error.
"""

import argparse
import concurrent.futures
import json
import os
import re
import shlex
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILES = os.path.join(ROOT, "corpus", "files")
WALKER = [sys.executable, "-I", os.path.join(ROOT, "scripts", "walk-segments.py")]
DECODE_REF = [sys.executable, "-I", os.path.join(ROOT, "scripts", "decode-ref.py")]
FILE_GROUPS = ["jbig2dec", "artifex-tests", "serenity", "hayro-jbig2"]
DEFAULT_TYPES = {0, 4, 6, 7, 16, 20, 22, 23, 36, 38, 39, 40, 42, 43, 48, 49, 50, 51, 52, 53, 62}
HASH_RE = re.compile(r"^[0-9a-f]{40}$")

# File name -> (reason, stream of the same directory coding the same image or None).
# Seeded with the findings of task 3.9 (progress.md Gotchas, "Pages (3.9)"); refinement and
# intermediate regions added by task 4.7.
NYI36 = "jbig2dec 0.20 does not implement the intermediate generic region (36, NYI)"
PAGE_REF = ("jbig2dec refines against the whole page with DX = DY = 0 instead of the page "
            "area under the region (7.4.7.4)")
# Symbol dictionaries and text regions (task 5.6). Every hayro stream below codes the image
# of its reference `honeycomb` (tests/*.rs), which jbig2dec decodes from `symbol.jbig2`; every
# SerenityOS `bitmap-symbol-*` stream codes the image of `bitmap.jbig2`.
CTX = ("jbig2dec 0.20 does not implement 'bitmap coding context used/retained' (7.4.2.2 "
       "steps 3, 7: NYI, the page stays blank)")
LONGREFS = ("jbig2dec 0.20 decodes nothing for a segment that refers to more than 4 segments "
            "(long-form referred-segment count): blank page or 'page has no image'")
TABLEBUILD = ("jbig2dec 0.20's Huffman table builder fails on prefix lengths B.3 accepts "
              "('ran off the end of the entries table': run-code, symbol ID or user table)")
HUFFREFINE = ("jbig2dec 0.20 decodes a Huffman-coded refinement with the segment's arithmetic "
              "state instead of a fresh decoder on the BMSIZE bytes (6.4.11, 6.5.8.2.2; task "
              "5.1/5.2 choice after SerenityOS): it loses the bit position ('unpopulated huffman "
              "table entry') or decodes another image")
TABLESHORT = ("jbig2dec 0.20 rejects a code table segment whose lines end exactly at the end "
              "of its data (off-by-one length check, JBIG2/Huffman.lean): 'segment too short'")
LENIENT_ID = ("hayro lenient: a symbol ID >= SBNUMSYMS is malformed here (text b = 2; jbig2dec "
              "drops the instance, hayro the region); 7.4 decides")
LENIENT_OOB = ("hayro lenient: a strip without its final OOB is refused here (5.1 strictness: "
               "an instance beyond SBNUMINSTANCES; jbig2dec stops at SBNUMINSTANCES); 7.4 "
               "decides")
# Pattern dictionaries and halftone regions (task 6.5).
HDEFPIXEL = ("jbig2dec 0.20 fills a halftone region with HDEFPIXEL = 1 with the byte 0x01 "
             "(memset) instead of all ones (progress.md Gotchas 6.1)")
NYI20 = ("jbig2dec 0.20 does not keep an intermediate halftone region (20): the immediate "
         "refinement (42) referring to it fails ('failed to find reference bitmap')")
WIDEPAT = ("jbig2dec 0.20 stores the pattern dictionary's AT pixel A1 = (-HDPW, 0) in an int8 "
           "and refuses HDPW > 128 ('template pixel is out of field'); accepted here (6.1)")
DEADREFS = ("T.89 striped stream: every halftone region refers to the pattern dictionary with "
            "retention bit 0 (7.2.4), so the second region refers to a released segment "
            "(segmentGraph deadReference; progress.md Gotchas 1.6); Tests/Decode.lean decodes "
            "it with deadRefs := true and compares with jbig2dec; 7.4 decides the default")
KNOWN = {
    # hayro-jbig2: every refine_* stream codes `truchet`, = jbig2dec's generic_template0
    "composite_and_xnor_refine.jbig2": (NYI36, "composite_and_xnor.jbig2"),
    "composite_or_xor_replace_refine.jbig2": (NYI36, "composite_or_xor_replace.jbig2"),
    "memory_intermediate_regions.jbig2":
        (NYI36 + "; the regions are never placed (blank page, retain bits 0: not stored)",
         None),
    "refine_lossless.jbig2": (NYI36, "generic_template0.jbig2"),
    "refine_refined_region.jbig2": (NYI36, "generic_template0.jbig2"),
    "refine_template0.jbig2": (NYI36, "generic_template0.jbig2"),
    "refine_template0_custom_at.jbig2": (NYI36, "generic_template0.jbig2"),
    "refine_template0_custom_at_tpgron.jbig2": (NYI36, "generic_template0.jbig2"),
    "refine_template0_tpgron.jbig2": (NYI36, "generic_template0.jbig2"),
    "refine_template1.jbig2": (NYI36, "generic_template0.jbig2"),
    "refine_template1_tpgron.jbig2": (NYI36, "generic_template0.jbig2"),
    "refine_trailing_7fff_stripped_many.jbig2": (NYI36, "generic_template0.jbig2"),
    "refine_page_part.jbig2": (PAGE_REF, "generic_template0.jbig2"),
    "lenient_intermediate_page_refinement.jbig2":
        ("hayro lenient: an intermediate refinement (40) with no reference breaks 7.3.1 "
         "(refCount, segmentGraph); 7.4 decides", None),
    "lenient_refinement_of_immediate_region.jbig2":
        ("hayro lenient: a refinement refers to an immediate region, 7.3.1 (refType, "
         "segmentGraph); 7.4 decides", None),
    # SerenityOS: the bitmap-refine* streams code the image of bitmap.jbig2
    "bitmap-composite-and-xnor-refine.jbig2": (NYI36, "bitmap-composite-and-xnor.jbig2"),
    "bitmap-composite-or-xor-replace-refine.jbig2":
        (NYI36, "bitmap-composite-or-xor-replace.jbig2"),
    "bitmap-refine-customat-tpgron.jbig2": (NYI36, "bitmap.jbig2"),
    "bitmap-refine-customat.jbig2": (NYI36, "bitmap.jbig2"),
    "bitmap-refine-lossless.jbig2": (NYI36, "bitmap.jbig2"),
    "bitmap-refine-refine.jbig2": (NYI36, "bitmap.jbig2"),
    "bitmap-refine-template1-tpgron.jbig2": (NYI36, "bitmap.jbig2"),
    "bitmap-refine-template1.jbig2": (NYI36, "bitmap.jbig2"),
    "bitmap-refine-tpgron.jbig2": (NYI36, "bitmap.jbig2"),
    "bitmap-refine.jbig2": (NYI36, "bitmap.jbig2"),
    "bitmap-trailing-7fff-stripped-harder-refine.jbig2": (NYI36, "bitmap.jbig2"),
    "bitmap-refine-page-subrect.jbig2": (PAGE_REF, "bitmap.jbig2"),
    "generic_template0_ext.jbig2":
        ("extended template: jbig2dec refuses it (no oracle)", "generic_template0.jbig2"),
    "generic_template0_ext_custom_at.jbig2":
        ("extended template: jbig2dec refuses it (no oracle)", "generic_template0.jbig2"),
    "generic_template0_ext_custom_at_tpgdon.jbig2":
        ("extended template: jbig2dec refuses it (no oracle)",
         "generic_template0_custom_at_tpgdon.jbig2"),
    "generic_unknown_length_custom_at.jbig2":
        ("jbig2dec mis-measures the unknown data length (FF AC inside the AT bytes)",
         "generic_template0.jbig2"),
    "lenient_colour_region.jbig2":
        ("hayro lenient: COLEXTFLAG region is unsupported here (1.4); 7.4 decides", None),
    "lenient_mmr_rows_missing.jbig2":
        ("hayro lenient: MMR data ends before the last row, truncated here (3.7a); "
         "jbig2dec leaves the rows white; 7.4 decides", None),
    "lenient_reserved_region_flags.jbig2":
        ("hayro lenient: reserved region flag bits are malformed here (1.4); 7.4 decides",
         None),
    # task 5.6: symbol dictionaries and text regions
    "symbol_context_reuse.jbig2": (CTX, "symbol.jbig2"),
    "symbol_context_reuse_refine.jbig2": (CTX, "symbol.jbig2"),
    "symbol_huffman_context_reuse_refine.jbig2": (CTX, "symbol.jbig2"),
    "symbol_huffman_context_reuse_refine_table.jbig2": (CTX, "symbol.jbig2"),
    "symbol_huffman_refine_after_arithmetic.jbig2": (CTX, "symbol.jbig2"),
    "bitmap-symbol-context-reuse.jbig2": (CTX, "bitmap.jbig2"),
    "bitmap-symbol-context-reuse-refagg.jbig2": (CTX, "bitmap.jbig2"),
    "bitmap-symbol-context-reuse-huffman-refagg.jbig2": (CTX, "bitmap.jbig2"),
    "symbol_many_dictionaries.jbig2": (LONGREFS, "symbol.jbig2"),
    "huffman_text_refine_custom_sizes_offsets.jbig2": (LONGREFS, "symbol.jbig2"),
    "bitmap-symbol-manyrefs.jbig2": (LONGREFS, "bitmap.jbig2"),
    "bitmap-symbol-texthuffrefinecustom.jbig2": (LONGREFS, "bitmap.jbig2"),
    "bitmap-symbol-texthuffrefinecustomposdims.jbig2": (LONGREFS, "bitmap.jbig2"),
    "huffman_custom_aggregate_count.jbig2": (TABLEBUILD, "symbol.jbig2"),
    "huffman_custom_table_long_prefixes.jbig2": (TABLEBUILD, "symbol.jbig2"),
    "huffman_many_symbols.jbig2": (TABLEBUILD, "symbol.jbig2"),
    "symbol_huffman_aggregate.jbig2": (TABLEBUILD, "symbol.jbig2"),
    "symbol_huffman_aggregate_then_refine.jbig2": (TABLEBUILD, "symbol.jbig2"),
    "bitmap-symbol-symhuffrefine-textrefine.jbig2": (TABLEBUILD, "bitmap.jbig2"),
    "bitmap-symbol-symhuffrefine-textrefine-export.jbig2": (TABLEBUILD, "bitmap.jbig2"),
    "bitmap-symbol-symhuffrefineseveral.jbig2": (TABLEBUILD, "bitmap.jbig2"),
    "huffman_custom_tables.jbig2": (TABLESHORT, "symbol.jbig2"),
    "huffman_text_refine_custom.jbig2": (TABLESHORT, "symbol.jbig2"),
    "huffman_text_refine_custom_data_size.jbig2": (TABLESHORT, "symbol.jbig2"),
    "bitmap-symbol-symhuffrefineone.jbig2": (HUFFREFINE, "bitmap.jbig2"),
    "symbol_huffman_refine_one.jbig2": (HUFFREFINE, "symbol.jbig2"),
    "symbol_huffman_refine_offsets.jbig2": (HUFFREFINE, "symbol.jbig2"),
    **{n + ".jbig2": (HUFFREFINE, "symbol.jbig2") for n in [
        "huffman_text_refine", "huffman_text_refine_b15", "huffman_text_refine_custom_offsets",
        "huffman_text_refine_custom_sizes", "huffman_text_refine_custom_x_offset",
        "huffman_text_refine_different_offset_tables", "huffman_text_refine_global_tables",
        "huffman_text_refine_large_offsets", "symbol_huffman_refine_text_refine",
        "symbol_huffman_refine_text_refine_export"]},
    **{n + ".jbig2": (HUFFREFINE, "bitmap.jbig2") for n in [
        "bitmap-symbol-texthuffrefine", "bitmap-symbol-texthuffrefineB15",
        "bitmap-symbol-texthuffrefinecustomdims", "bitmap-symbol-texthuffrefinecustompos-global",
        "bitmap-symbol-texthuffrefinecustompos", "bitmap-symbol-texthuffrefinecustomsize"]},
    "text_instance_far_left.jbig2":
        ("jbig2dec 0.20 renders an instance placed far to the left differently from hayro's "
         "reference image (honeycomb)", "symbol.jbig2"),
    "lenient_failing_region.jbig2": (LENIENT_ID, None),
    "lenient_symbol_out_of_range.jbig2": (LENIENT_ID, None),
    "lenient_missing_final_oob.jbig2": (LENIENT_OOB, None),
    "lenient_missing_final_oob_huffman.jbig2": (LENIENT_OOB, None),
    "lenient_missing_reference.jbig2":
        ("hayro lenient: a reference to a missing segment (refMissing, segmentGraph); 7.4 "
         "decides", None),
    "malformed_symbol_dictionary_garbage_data.jbig2":
        ("hayro malformed: garbage symbol dictionary data, refused here (symbolDict b = 4) "
         "as by hayro; jbig2dec decodes something", None),
    "malformed_huffman_value_out_of_range.jbig2":
        ("hayro malformed: a user-table value past 32 bits; Huffman values are unbounded Int "
         "here (JBIG2/Huffman.lean), hayro refuses them, jbig2dec refuses the table "
         "(off-by-one)", None),
    # task 6.5: pattern dictionaries and halftone regions. hayro's halftone_* streams code
    # one of two reference images (jbig2dec decodes them from halftone.jbig2 and
    # halftone_tiles_replace.jbig2); SerenityOS's bitmap-halftone-* code bitmap.jbig2.
    **{n + ".jbig2": (HDEFPIXEL, other) for n, other in [
        ("halftone_tiles_and", "halftone_tiles_replace.jbig2"),
        ("halftone_tiles_xnor", "halftone_tiles_replace.jbig2"),
        ("halftone_combination_operators", "halftone_tiles_replace.jbig2"),
        ("composite_page_default_pixel_and", "composite_page_default_pixel_replace.jbig2"),
        ("bitmap-halftone-composite", "bitmap.jbig2")]},
    "halftone_then_refine.jbig2": (NYI20, "halftone.jbig2"),
    "halftone_then_refine_default_pixel.jbig2": (NYI20 + "; " + HDEFPIXEL, "halftone.jbig2"),
    "bitmap-halftone-refine.jbig2": (NYI20, "bitmap.jbig2"),
    "halftone_pattern_width_129.jbig2": (WIDEPAT, "halftone_pattern_width_128.jbig2"),
    "halftone_pattern_width_255.jbig2": (WIDEPAT, "halftone_pattern_width_128.jbig2"),
    "halftone_single_pattern.jbig2":
        ("jbig2dec 0.20 decodes one bit plane when HNUMPATS = 1 (HBPP = 0, no coded data): "
         "'failed to read first byte ... initializing arithmetic decoder'",
         "halftone_single_pattern_mmr.jbig2"),
    "memory_halftone_grid.jbig2":
        ("hayro memory: a 1024 x 1024 grid (2^20 cells <= maxGridCells 2^24) of 1 x 1 patterns "
         "with no coded data; decoded here (the MQ decoder reads 0xFF past the end, as for "
         "every region; Limits.tight refuses it), jbig2dec refuses an arithmetic decoder on "
         "empty data, hayro its 48 KiB memory budget", None),
    "lenient_gray_value_out_of_range.jbig2":
        ("hayro lenient: a grey value > GRAYMAX is malformed here (halftone b = 3, the spec "
         "6.1; SerenityOS and hayro strict mode agree), jbig2dec clamps it; 7.4 decides",
         None),
    "lenient_end_of_page_of_previous_page.jbig2":
        ("hayro lenient: an end of page segment of an earlier page (segmentGraph); 7.4 "
         "decides", None),
    "lenient_page_count_mismatch.jbig2":
        ("hayro lenient: the file header's page count differs from the pages (pageCount, "
         "segmentGraph); 7.4 decides", None),
    "lenient_page_without_end_of_page.jbig2":
        ("hayro lenient: a page without its end of page segment (missingEndOfPage, "
         "segmentGraph); 7.4 decides", None),
    **{f"{n}-stripe.jb2": (DEADREFS, None) for n in [
        "200-10-0", "200-10-45", "200-2-0", "200-20-0", "200-20-45", "200-3-0", "200-3-45",
        "200-4-0", "200-4-45", "200-5-0", "200-5-45", "200-6-0", "200-6-45", "200-8-0",
        "200-8-45"]},
}

# Streams on which jbig2dec 0.20 does not terminate (minutes of CPU, killed by the timeout):
# not given to the oracle; our decoder must refuse them (hayro's malformed set).
JBIG2DEC_LOOPS = {
    "malformed_symbol_dictionary_empty_height_classes.jbig2":
        "hayro malformed: height classes without symbols; refused here (symbolDict b = 7)",
}


def corpus_files():
    out = []
    for g in FILE_GROUPS:
        base = os.path.join(FILES, g)
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames.sort()
            for name in sorted(filenames):
                if name.endswith((".jb2", ".jbig2")):
                    out.append(os.path.relpath(os.path.join(dirpath, name), ROOT))
    return out


def run(cmd, timeout=900):
    try:
        p = subprocess.run(cmd, cwd=ROOT, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, b"", b"<timeout>"
    except OSError as e:
        return None, b"", f"<cannot run: {e}>".encode()
    return p.returncode, p.stdout, p.stderr


def types_of(path):
    code, out, _ = run(WALKER + ["--types", path])
    if code != 0:
        return None
    try:
        return set(json.loads(out.decode())["types"])
    except (ValueError, KeyError):
        return None


def lean_hash(lean, path):
    """("ok", hash) | ("error", message) | ("crash", message)."""
    code, out, err = run(lean + ["--hash", path])
    lines = out.decode("utf-8", "replace").split()
    msg = err.decode("utf-8", "replace").strip().splitlines()
    if code == 0 and len(lines) == 1 and HASH_RE.match(lines[0]):
        return "ok", lines[0]
    if code == 1:
        return "error", msg[-1] if msg else "<no message>"
    return "crash", f"exit {code}: {(msg or lines or ['<no output>'])[-1]}"


def ref_hash(path):
    """("ok", hash) | ("error", detail) | ("skipped", detail)."""
    code, out, err = run(DECODE_REF + ["--oracle", "jbig2dec", "--json", "-", path])
    try:
        r = json.loads(out.decode())["oracles"]["jbig2dec"]
    except (ValueError, KeyError):
        return "error", f"decode-ref.py exit {code}: {err.decode('utf-8', 'replace')[-200:]}"
    status, detail = r.get("status"), r.get("detail", "")
    own = r.get("own_hash") or r.get("hash")
    if status == "skipped":
        return "skipped", detail
    if status == "ok" and own:
        return "ok", own
    padding_only = ("differs from the PBM hash" in detail and "FATAL" not in detail
                    and detail.startswith("rc=0"))
    if status == "failed" and padding_only and r.get("own_hash"):
        return "ok", r["own_hash"]
    return "error", detail


def compare(lean, path, ref_cache):
    name = os.path.basename(path)
    ls, lv = lean_hash(lean, path)
    if name in JBIG2DEC_LOOPS:
        if ls == "error":
            return "both_fail", (f"both fail {path}: lean {lv} | jbig2dec does not terminate "
                                 f"(not run) -- {JBIG2DEC_LOOPS[name]}")
        return "unexplained", f"DIFFER {path}: lean {ls} {lv}, expected a refusal"
    rs, rv = ref_hash(path)
    if rs == "skipped":
        return "skipped", rv
    if ls == "crash":
        return "unexplained", f"LEAN CRASH {path}: {lv}"
    if ls == "ok" and rs == "ok" and lv == rv:
        return "same", None
    if ls == "error" and rs == "error":
        return "both_fail", f"both fail {path}: lean {lv} | jbig2dec {rv[-120:]}"
    if ls == "ok" and rs == "ok":
        why = f"hashes differ: lean {lv}, jbig2dec {rv}"
    elif ls == "ok":
        why = f"lean decodes, jbig2dec fails ({rv[-120:]})"
    else:
        why = f"lean fails ({lv}), jbig2dec decodes"
    if name in KNOWN:
        reason, other = KNOWN[name]
        if other is None:
            return "known", f"known deviation {path}: {why} -- {reason}"
        op = os.path.join(os.path.dirname(path), other)
        if op not in ref_cache:
            ref_cache[op] = ref_hash(op)
        os_, ov = ref_cache[op]
        if ls == "ok" and os_ == "ok" and lv == ov:
            return "known", (f"known deviation {path}: {why} -- {reason}; "
                             f"our page = jbig2dec's {other}")
        return "unexplained", (f"DIFFER {path}: {why} -- known deviation ({reason}) but our "
                               f"page != jbig2dec's {other} ({os_} {ov})")
    return "unexplained", f"DIFFER {path}: {why}"


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--lean-cmd", default="lake exe page-dump",
                    help="command printing the Lean hash with --hash FILE (default: %(default)s)")
    ap.add_argument("--types", default="",
                    help="comma-separated segment type codes added to the supported set")
    ap.add_argument("--only", default=None, help="only streams whose path contains SUBSTR")
    ap.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args()
    try:
        extra = {int(t) for t in a.types.split(",") if t.strip()}
    except ValueError:
        ap.error("--types takes comma-separated integers")
    supported = DEFAULT_TYPES | extra
    if not os.path.isdir(FILES):
        print("corpus/files missing: run python3 -I scripts/fetch-corpus.py; comparison skipped")
        return 0
    code, _, _ = run(["jbig2dec", "--version"])
    if code != 0:
        print("jbig2dec not installed: comparison skipped")
        return 0
    lean = shlex.split(a.lean_cmd)
    files = [p for p in corpus_files() if a.only is None or a.only in p]

    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, a.jobs)) as ex:
        types = list(ex.map(types_of, files))
    chosen = [p for p, t in zip(files, types) if t is not None and t <= supported]
    unparsed = sum(t is None for t in types)

    ref_cache = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, a.jobs)) as ex:
        results = list(ex.map(lambda p: compare(lean, p, ref_cache), chosen))
    counts = {}
    for p, (kind, msg) in zip(chosen, results):
        counts[kind] = counts.get(kind, 0) + 1
        if msg and (kind in ("unexplained", "known") or a.verbose):
            print(msg)
    if counts.get("skipped"):
        print("jbig2dec skipped by decode-ref.py: comparison incomplete")
    print(f"{len(files)} streams, {unparsed} not parsed by the walker, {len(chosen)} with "
          f"supported types {sorted(supported)}: {counts.get('same', 0)} identical, "
          f"{counts.get('both_fail', 0)} both fail, {counts.get('known', 0)} known deviations, "
          f"{counts.get('unexplained', 0)} unexplained differences")
    return 1 if counts.get("unexplained") else 0


if __name__ == "__main__":
    sys.exit(main())

# Palomar preparation

This directory records how to verify a QRS release for Palomar. It is not a
submission, registry entry, or assertion that a snapshot has passed preflight.
A local build and an official full preflight are separate milestones.

## One configuration per result family

Use stable, distinct project and Comparator paths for substantial paper
results. Each configuration has its own independently readable Challenge,
matching Solution, metadata, and paper-to-Lean statement map. Multiple
declarations may share one configuration when they form one research result.
Examples and ancillary lemmas may explain a result but must not stand in for
the main theorem. The root configuration checks the QRS finite-table representation theorem;
its scope and exact source comparison are in [QRS-REPRESENTATION.md](QRS-REPRESENTATION.md).

Index every released family against its [existing verification material](../../VERIFICATION.md):
QRS theory, random 3-SAT, Erdős–Rényi colouring, random regular graph
colouring, Zigzag, triangle removal, the sum-free process, the hypercube
process and long-range spin glasses. Use the exact assumptions,
quantifiers, probability model and limit order of the source theorem.
Record missing endpoints and known differences explicitly. Existing receipts
belong to their pinned source revisions; module edits require new receipts.

## Before an official full preflight

1. Run `python3 scripts/check_lean_sources.py --ref <release-SHA>` on the release checkout. This
   covers tracked Lean files even outside the selected Lake project. Enforce
   the repository, Git, archive, toolchain, locked dependency, and licence
   requirements as well as the Lean header and line rules.
2. Pin each submission project to Lean 4.37.1 and the matching resolved Mathlib
   revision. Rebuild each configured Solution from clean project objects.
   Check every compared declaration's transitive axioms; only the three
   standard Lean axioms are permitted. Treat the Challenge's explicit proof
   placeholders separately.
3. Check that the Challenge stays within 1,000 physical lines and 100 KiB and
   that its transitive dependencies use only Palomar-approved packages.
   Include required mathematical definitions in the Challenge. Comparator
   must check the same theorem statements and the listed definitions, not
   merely that their two files compile.
4. Fill an [acceptance record](ACCEPTANCE.md) per configuration. Check the
   source publication chronology, closest prior work, exact scope, licences,
   contributions and recorded level of review. An AI check is not human review.
5. Run the [official submission workflow](https://github.com/PalomarRegistry/PalomarSubmission)
   in full preflight mode on the exact public snapshot using a single pinned
   verifier commit. Keep the workflow URL and mechanical report. A green local
   build is not a replacement for this report.

Formal submission requires confirming the public snapshot, selected
configuration and authorization. Permanent registration is a separate
decision after the official report. No command here authorizes either.

## Random 3-SAT proof sources and snapshot size

The published 3-SAT replay recovers 625 omitted Lean sources from checked-in
inputs and validates each recovered blob against its frozen source manifest.
That replay is not a standalone Palomar configuration. Materializing those
sources with module headers takes about 565 MiB before adding any other files;
a direct check-in exceeds the 500 MiB snapshot limit even in a separate
repository. The recovered sources pass the per-file source-size check, which
does not address the snapshot size. A 3-SAT entry would require a smaller,
revalidated source representation or a verifier-supported build layout; an
entry-point wrapper alone is not sufficient. The original replay remains
available as historical verification at its pinned revision.

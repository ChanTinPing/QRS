# Verification of a QRS source snapshot

[Statement index and paper links](README.md) · [Issue 34](https://github.com/ChanTinPing/sun-prize-research/issues/34) · [Verification guide](../../VERIFICATION.md)

Each of the 14 configurations has a separate record. A record names the
full Git commit it checked. The commit that stores the completed reports
therefore comes **after** the proof revision. Check the [record index
on the project branch](https://github.com/ChanTinPing/QRS/blob/refs/heads/palomar/lean4371/docs/palomar/ACCEPTANCE.md)
for that revision's results. When reading a different checkout, match
the complete source hash before using any result.

## Reproduce the records

Use a fresh checkout at the proof revision. Prepare the pinned dependencies
and a separate copy of [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).
The [root commands](README.md#audit-and-comparison-commands) cover the
Python requirements and Windows-specific options.

```sh
git rev-parse HEAD
lake exe cache get
lake env python3 -B scripts/palomar.py --official /path/to/PalomarSubmission --snapshot --headers --cold --compare
```

A successful run writes `.lake/palomar/local-check.json` and one Markdown
record per entry. The batch starts with an empty QRS build directory.
A failed run stops before writing a combined report. If rerunning in an
existing checkout, always check the command's exit code and the hash
inside the report.

## What each record covers

| Check | Evidence |
| --- | --- |
| Repository | Commit, selected configuration, metadata path, Lean file count, line and byte limits |
| Dependencies | Lean and Mathlib pins, external imports of each Challenge |
| Mathematics | Paper references, exact Lean names, hypotheses, scope and review notes |
| Proof | Per-theorem axiom reports, statement comparison, exports and Lean kernel result |
| Official verification | Separately record the full preflight, workflow URL, pinned verifier, mechanical report and any runner exception |
| Submission and registration | Confirm the authorization relationship, redistribution rights and existing ID before submitting. Obtain separate consent to publish a reviewed version. |

Local results do not establish official verification, editorial review
or registration. Unchecked items remain open.

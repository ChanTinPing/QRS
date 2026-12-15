# Attempts that preserve the order of a report

[Paper, §5](../qrs.pdf#page=5) · [Lean: RetentionOrder](../../../lean/lean-4.34.1/Response/QRS/RetentionOrder.lean)

The checked statements concern a nonnegative insertion table with positive fees and nonconstant normalized answer. Draw **one** report, then attempt $k$ independent completions conditional on that report, retaining it only if all succeed. This uses weight $s^k$, not weight $s$ followed by $k$ reads.

- `MomentWT.preserves_successes` proves the order-$k$ update for the $k$-success selection.
- `MomentWT.preservesOrder_iff` characterizes the positive weights, up to a constant, which preserve matched order-$k$ summaries **over all finite experiments** in the stated model.

This note does not claim the stronger converse for a single summary fiber or for an arbitrary multistage insertion.

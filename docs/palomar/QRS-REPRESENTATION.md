# QRS representation: statement correspondence

| Paper conclusion | Lean declaration | Scope and exclusions |
| --- | --- | --- |
| [QRS manuscript, §1, “Representation”](https://github.com/ChanTinPing/QRS/blob/d8384d4afc7173b1db1984b8cdf80af478ed35c0/papers/qrs/standalone/theory-body.tex#L34-L37) | `Response.QRS.merge_iff_unique_table` | The slot set and every slot's input alphabet are finite. The output type need not be finite. Input and output masses are nonnegative functions, not necessarily normalized. Every slot must respect merging arbitrary nonnegative masses. Uniqueness is of the table, not the implementation. The following stochastic realization result is a separate theorem. |

The Challenge exposes the merge law and table evaluation explicitly and does
not import QRS implementation files. The Solution's proof is drawn from
[`Foundation.lean` at the pinned pre-module revision](https://github.com/ChanTinPing/QRS/blob/d8384d4afc7173b1db1984b8cdf80af478ed35c0/lean/lean-4.34.1/Response/QRS/Foundation.lean).
Nonnegativity makes each additive ray monotone, so it is scalar-linear;
expanding in the finite point-mass bases then determines the coefficients.
The relationship to classical finite multilinear representation is material:
this record identifies the exact QRS result but does not claim priority.

The local build, Comparator verification, official full preflight and
registry evaluation are separate. See the [acceptance record](ACCEPTANCE.md).

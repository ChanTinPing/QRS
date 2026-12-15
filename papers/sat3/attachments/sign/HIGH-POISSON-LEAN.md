# Exact weighted Poisson arms

[FaceHighTilt](../../../../lean/lean-4.34.1/Response/SATSign/FaceHighTilt.lean) verifies the basic operation in [the shared-warning proof](../estimates/COMMON-WARNING.md#2-shared-warning-and-its-overlap-price), on the same real survival and finite-rate Poisson arm as the release code.

Attach a scalar survival \(s\in[0,1]\) and a mass \(w\in[0,1]\) to every mark. Weight the whole arm by the product of its \(w\)'s. The normalized law of the survival product is **exactly** the ordinary product arm with new rate \(d\,\mathbb Ew\), and single-mark law obtained by tilting by \(w/\mathbb Ew\). The proof computes the powers as Poisson exponentials and then identifies the probability law by compact moment separation. This gives arbitrary measurable tests, not just the estimating powers.

\`highPoisson_split\` verifies a split into independent arms whenever their intensity-weighted mark moments add. Decreasing tests increase when the removed arm is reinserted. For another arm of rate \(h\), the increment is at least \(h e^{-h}\) times the effect of a single independent mark: discard only the nonnegative effects of two or more insertions. This is a derivative-free proof of the elementary positive-increment step. The inverse survival cost is also computed exactly as a Poisson exponential where its mark expectation is integrable.

These lemmas are a reusable transport step, not yet the complete shared-blue warning inequalities. The concrete law must still identify the marked and unmarked weights and telescope or integrate the positive increments.

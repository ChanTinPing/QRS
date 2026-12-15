# The capped criterion and its outstanding input

This is the verification entry point for [Warning II §§3–5](WARNING-LOW.md). [uniform_capped](../../../lean/lean-4.34.1/Response/Regular/CappedLimit.lean) covers all fixed $0<t\le1/2$ and $0<\eta\le10^{-6}$, all sufficiently large $k$, all integer word lengths $d=n+1$ with $|n-2k\log k|\le C\log k$ for fixed $C$, every fixed point in the bracket, and every feasible symmetric coupling satisfying the specified hard centre cutoff.

The formal conclusion includes the exact row normalization, endpoint logarithm and first-variation identity for the capped test. The uniqueness implication has one additional hypothesis, [budgetEstimate](../../../lean/lean-4.34.1/Response/Regular/BudgetUnique.lean):
$$
 \sum_a r_a^0\log G_a(1)\le D_0/4+dtE/12 .
$$
This bound is still open in Lean. The mathematical argument in [Warning II (8)](WARNING-LOW.md) uses a suitable choice of the constants and proves the stronger $D_0/8+o(D_0+dE)$, which suffices for the displayed hypothesis at fixed $t>0$. The theorem does not assert the bound for arbitrary $t,\eta$.

## Verification chain

* [CappedTable](../../../lean/lean-4.34.1/Response/Regular/CappedTable.lean) uses the [complementary cap](CAPPED.md) and replaces exactly the rows $r_a<(k-1)^{-40}$. This threshold is at most $k^{-20}$ for $k\ge5$. The latter is used exclusively as an upper bound for the cost of replacement.
* [PairBudget](../../../lean/lean-4.34.1/Response/Regular/PairBudget.lean) requires only nonnegative joint masses, a lower bound on the product of opposite entries and a quantitative gain in their sum. Before replacement the joint mass is $r_a M_a(b)$ in the notation of Warning II. [BudgetScale](../../../lean/lean-4.34.1/Response/Regular/BudgetScale.lean) and [BudgetReversal](../../../lean/lean-4.34.1/Response/Regular/BudgetReversal.lean) pass to the normalized directional test, including zero empirical rows. On replaced rows its unnormalized ratio to the planted conditional kernel is $r_b/\mu_b$.
* [BudgetCancel](../../../lean/lean-4.34.1/Response/Regular/BudgetCancel.lean) gives the first derivative identity for the actual conditional product. [BudgetEntropy](../../../lean/lean-4.34.1/Response/Regular/BudgetEntropy.lean) bounds the loss from the small rows by $d w D_1$ with the explicit $w$ in [the absorption calculation](LOCAL.md). In particular the proof carries no error independent of divergence.
* [CappedCriterion](../../../lean/lean-4.34.1/Response/Regular/CappedCriterion.lean) applies these results to the actual planted couplings and [BudgetUnique](../../../lean/lean-4.34.1/Response/Regular/BudgetUnique.lean) discharges the final uniqueness argument. The two [squared bounds](SQUARES.md), [frequency estimates](PORT-CAPS.md) and [port comparison](COMPARISON.md) have separate verification entries.

The remaining conditional estimate involves the second moment of the first derivative, the expansion at regular rows and the irregular-row contributions of [ER VI](../../er/attachments/ER-PINS.md). Exact centering alone does not bound these contributions.
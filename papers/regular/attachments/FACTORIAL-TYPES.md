# Exact matching coefficient on star types

[Pivot.single_types and Pivot.double_types](../../../lean/lean-4.34.1/Response/Regular/PivotTypes.lean) give the full finite sum for one or two replicas under arbitrary restrictions on the histogram of complete stars. This is the step before Stirling in [the lattice calculation](PIVOT.md). Restrictions on the resulting graph, such as a prohibition on residual cycles, need additional work.

Take $N$ vertices, $m$ pairs and $Nd=2m$. Let $t_x$ count stars and $c_a$ their aggregate directed port counts. Write $\tau$ for reversal, $B$ for its set of orbits, $s_b$ for the cardinality of orbit $b$, and $u_b=\lfloor\sum_{a\in b} c_a/2\rfloor$. For a nonsymmetric port table the type contributes zero. Otherwise the expected number of compatible words of this type is exactly
$$
\frac{N!}{\prod_x t_x!}
\frac{m!\,\prod_a c_a!\,\prod_b s_b^{u_b}}{(2m)!\,\prod_b u_b!}.
$$
Summing the expression over the selected types gives the required expectation. Empty cells and orbits are allowed. The size of an orbit is one or two.

Here are the finite steps.

1. For a fixed word, permutations producing any specified word of the same histogram are exactly independent bijections between the corresponding letter fibres. Thus [the number of words](../../../lean/lean-4.34.1/Response/Regular/PivotWays.lean) is the multinomial coefficient.
2. A reversal-compatible word on ordered pairs is specified by its first-end letters. Project them to their orbits. A projected word of histogram $u$ has $\prod_b s_b^{u_b}$ lifts, by independent choices at the individual positions. [The quotient count](../../../lean/lean-4.34.1/Response/Regular/PivotOrbits.lean) uses the fact that equality of directed histograms after duplicating by reversal is equivalent to equality of projected histograms before duplication.
3. At a fixed port of reversal, an incoming hard colour equal to the outgoing colour would erase the unique missing colour, contradicting validity. Thus only the all-wildcard state can occur at a fixed port, in either alphabet. Symmetry and the even total make its count even. For each other orbit, assign all its pairs to one chosen orientation. Together with half the fixed count, these are integer first-end counts of total $m$. [Realization](../../../lean/lean-4.34.1/Response/Regular/PivotRealize.lean) constructs a compatible word with this histogram.
4. Divide the number of reversal-compatible port words by the total number with the given histogram, using [the permutation orbit identity](../../../lean/lean-4.34.1/Response/ER/Paired.lean). [The resulting probability](../../../lean/lean-4.34.1/Response/Regular/PivotProbability.lean) is constant on each star type. Multiplication by its multinomial coefficient gives [the summand](../../../lean/lean-4.34.1/Response/Regular/PivotCoefficient.lean).

All four steps in this note are checked in Lean. No local approximation to the pairing probability is used.
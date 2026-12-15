# The port divergence bound for a coupling of valid stars

Use the planted word law in [Planted words](PLANTED.md), restricted to the finite set of valid words. Here $n$ is the number of sites of each star. Let $k$ be the number of colours, $\mu$ the two-replica output law and $\mu^0$ the two-centre law of the product reference. Take an arbitrary nonnegative coupling $\nu$ with both marginal laws equal to the planted word law. Let $H$ be its averaged port table, $r$ its output law and $r^0$ its centre law. Denote the compatibility tensor by $K$, so that $H^\circ_{ab}=K_{ab}\mu_a\mu_b$.

## The support and the displacement

[GoodWord](../../../lean/lean-4.34.1/Response/Regular/GoodWord.lean) restricts to the valid subtype. The product reference is strictly positive there, under $0<p<1/k$ and positive validity probability. Its port table is unchanged. In particular any zero cell of the reference port table must have zero empirical count at every valid pair of words. Thus $H$ vanishes there as well. This implication is [table_support](../../../lean/lean-4.34.1/Response/Regular/TableSupport.lean). No lower bound on $\nu$ is needed.

For each label $a$, subtract its centre indicator from its empirical output frequency on the pair of words. [Displacement](../../../lean/lean-4.34.1/Response/Regular/Displacement.lean) proves that integrating this vector against the difference of the two laws gives
$$
 (r-\mu)-(r^0-\mu^0).
$$
The moment comparison then uses only [the two one-star factorial moments](SITES.md). The cross moment on the independent reference is the square of the mean. The two terms on the actual law reduce to the given marginals. See [Coupling](../../../lean/lean-4.34.1/Response/Regular/Coupling.lean) and [CoupledEstimate](../../../lean/lean-4.34.1/Response/Regular/CoupledEstimate.lean).

## A finite certificate

Let $M,N$ be the explicit bounds in [SITES](SITES.md) with $n$ sites. Suppose each single-centre probability is at most $u$ and each two-replica output cell has $\mu_a\ge v>0$. Use a clipping parameter $L\ge2$ and a separate log cap $B\ge1$. Put
$$
 R=\frac{8(4u+4N)+(2/L)(N+M)+4e^LM^2}{n^2},\qquad
 U=(q/(1-p)^2)^2,\qquad b=16R/v .
$$
Suppose $3p\le1$, $\mu/2\le\mu^0\le2\mu$ entrywise, $e^{-B}\le q^2v^2$, and $b(n/2)520U\le1/2$. The reference log cap follows from the lower bound $K_{ab}\ge q^2$ on nonzero kernel entries, by [PlantedLog](../../../lean/lean-4.34.1/Response/Regular/PlantedLog.lean). With the fixed-point and validity assumptions and $\mathcal F\ge0$, [coupled_divergence](../../../lean/lean-4.34.1/Response/Regular/CoupledDivergence.lean) yields
$$
 D_1\le544D_0+260bnB\,E.
$$
The theorem works on the actual ordered star pairs. It does not assume the sparse displacement bound, its weighted moment hypothesis, support inclusion, or positivity of actual port masses. It leaves the displayed parameter inequalities as explicit inputs. The separate symmetry assumption on $H$ is not needed for this estimate.
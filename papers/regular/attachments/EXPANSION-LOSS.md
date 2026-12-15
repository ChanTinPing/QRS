# Expansion loss in the warning count

This note applies [the finite exposure bound](EXPOSURE.md) to the actual random pairing and valid warnings. All parameters in that bound are now chosen in Lean. In particular, the cost of a tape and the cost of a prescribed set of matches are conclusions of the proof.

Write $N=|V|$, $d=n+1$, $2|E|=dN$ and fix a bijection $\phi:E\times\{0,1\}\to V\times[d]$. Shuffle the slots of the first set by a uniform permutation $\sigma$ and match the two images of each edge through $\phi\sigma$. Each perfect matching has the same number of such presentations. The count in [testedMean](../../../lean/lean-4.34.1/Response/Regular/TapeMean.lean) uses this permutation directly.

## Theorem

Fix any real $C$ and $0<\delta\le 10^{-6}$. For all sufficiently large $k$, suppose $|n-2k\log k|\le C\log k$ and
$$
 \frac{1-3/(5(k-1))}{k}\le p \le \frac{1-2/(5(k-1))}{k}.
$$
Write $q=1-kp^2$, $Z_d=Z(p,k,d)$ and $\theta$ for the input letter law with mass $p$ at each hard colour and $1-kp$ at the wildcard. For every fixed $\rho>0$ there is an $\eta>0$ such that, for all sufficiently large $N$ and every cutoff $r\ge\rho N$, the following holds.

Take any set of input tapes on which every vertex has a missing colour. For each tape let $\ell$ be the empirical distribution of the ordered pairs (input, output), with output given by the star rule. Assume on every such tape
$$
 q\ell_{ab}\le e^\eta\theta_a\theta_b
 \quad\text{for every }a,b,\qquad
 \ell_{ab}\ge e/(100k^2)\quad\text{if }a\ne b,\ \ell_{ab}>0 .
$$
Count all valid warnings having a tape in this set and violating the internal support restriction of [Pruned](PRUNED.md) at $r$. Let $X$ be their number. Then [expansion_loss](../../../lean/lean-4.34.1/Response/Regular/ExpansionLoss.lean) proves
$$
 q^{dN/2}\,\mathbb E X\le Z_d^N \exp(-\rho N/8).
$$
There is no fixed-point hypothesis beyond the displayed interval. These are measurable restrictions on individual tapes, with no probabilistic input about the frequency of matchings or violations.

## Proof

[valid_tape](../../../lean/lean-4.34.1/Response/Regular/ValidTape.lean) identifies the network equations with the star equations in both directions. The tape determines all outgoing messages and centres, and the matching must reverse the two letters at every paired slot. Conversely these constraints give a valid warning. [tape_mean](../../../lean/lean-4.34.1/Response/Regular/TapeMean.lean) proves the count identity, including arbitrary additional tests of the whole network assignment.

Give each compatible outcome mass $q^{|E|}/(Z_d^N\,|\mathrm{Perm}(E\times\{0,1\})|)$. On a fixed tape transposing same-class slots preserves both input and output. Composing the shuffling permutation with the transported swap is an involution of the compatible outcomes. Its action on the pairing is conjugation. Thus [the switch argument](../../../lean/lean-4.34.1/Response/Regular/TapeSwitch.lean) verifies the required symmetry.

To bound tape mass, put on port pairs $z=(a,b)$ and $z'$ the symmetric weight
$$
 K(z,z')=\mathbf1_{\{z'=(b,a)\}}\frac{q}{\theta_a\theta_b}.
$$
Each empirical row sum is at most $e^\eta$. The [symmetric pairing bound](../../er/attachments/PAIRING.md) bounds the expectation of the product of edge weights by
$$
 J=(dN+1)^{(k+1)^2} \exp(|E|\eta).
$$
Multiplying the product by all incoming letter probabilities gives exactly $q^{|E|}$ on compatible permutations and zero otherwise. Dividing by $Z_d^N$ yields the claimed fibre bound by $J$ times the independent star probability. This calculation [allows zero empirical cells](../../../lean/lean-4.34.1/Response/Regular/ReversalEstimate.lean). In particular no estimate on an inverse empirical entry is used.

For [the parameter choice](../../../lean/lean-4.34.1/Response/Regular/UniformExpansion.lean), take
$$
 B=8/k^3,\quad R=6/k,\quad Q=100k^2/(dN),\quad A=30000.
$$
The input estimates follow from $kZ_d\ge1/2$, $k^2(1-p)^d\le2$ and $1-2p\le(1-p)^2$, together with the interval for $p$. The degree satisfies $d\le3k\log k$ eventually. The second empirical condition gives $QM\ge e$ for all distinct-input classes needed for exposures. Finally choose $\eta=\rho/(2d)$. The bound $2J\,2^{-r}$ is at most $\exp(-\rho N/8)$ eventually since $\log 2\ge1/2$ and the polynomial degree is fixed as $N\to\infty$.

This proves an absolute upper bound relative to $Z_d^N/q^{dN/2}$. A relative statement under the normalized planted measure still requires a sufficiently large first moment in the retained empirical window. Other pruning tests and the local moment calculations remain separate.
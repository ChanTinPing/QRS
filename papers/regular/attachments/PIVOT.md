# Integer coordinates for the sharp pairing calculation

This gives a direct alternative to the conditional local limit theorem used in [Warning I, §3](WARNING-REDUCTION.md). It works for the deterministic reversal in that application. The formalized part below concerns the integer lattice. The subsequent asymptotic calculation explains how it enters.

## Prescribing every signed imbalance

Write $A$ for the input letters of a single star or a double star, $z$ for the all-wildcard letter and $X$ for the valid star words. A slot carries $(a,b)$ in outgoing, incoming order. Choose one orientation $e_j$ of each non-self reversal pair among the compatible states. Define the integer matrix $L$ on star multiplicity vectors by the total mass followed by one signed imbalance per $j$. For any star $x$, the $j$ entry of its column counts $e_j$ minus its reverse.

For $k\ge3$ and $d\ge 2k+1$, fix an output $a$. In a coordinate where $a$ is hard, put two of every other colour in $d-1$ slots, then blanks. In a wildcard coordinate fill those slots with blanks. For any compatible $b$ put $b$ in the remaining slot and call this star $x_{ab}$. Every outgoing letter is $a$, since deletion of a single slot leaves each required colour present, and in a wildcard coordinate at least two colours remain missing. This also applies to the double alphabet, where both coordinates use the same spare slot.

Let $D(a,b)$ denote the signed unit vector for the directed pair $(a,b)$, zero for $(z,z)$. Replacing $x_{az}$ by $x_{ab}$ contributes $D(a,b)-D(a,z)$. Consequently the signed star count

$$
[x_{ab}]-[x_{az}]-[x_{za}]+[x_{zz}]
$$

has zero total and imbalance $D(a,b)$. The all-wildcard star alone has total one and zero imbalance. This proves surjectivity of $L$ over the integers. No gcd or index factor remains. The construction permits either orientation for each pair.

A right inverse of $L$ exists over the integers. Choose an integral basis of its kernel and append the images of the coordinate vectors by this right inverse. The resulting integer coordinate map has determinant of absolute value one. At any prescribed total and signed imbalance, the remaining coordinates are a full copy of $\mathbb Z^r$, $r=|X|-1-h$, where $h$ is the number of oriented representatives. The nonnegative count constraint is still imposed when summing. The central planted point has every star probability strictly positive, so this constraint is inactive on bounded diffusive windows for large sizes.

Lean verifies [the hard input](../../../lean/lean-4.34.1/Response/Regular/PivotHard.lean), [the soft input](../../../lean/lean-4.34.1/Response/Regular/PivotSoft.lean), [single and double stars](../../../lean/lean-4.34.1/Response/Regular/PivotStock.lean), [the signed four-star identity](../../../lean/lean-4.34.1/Response/Regular/PivotSpread.lean), [surjectivity](../../../lean/lean-4.34.1/Response/Regular/PivotBalance.lean) and [the integral splitting](../../../lean/lean-4.34.1/Response/Regular/PivotCoordinates.lean). [PivotIntegral](../../../lean/lean-4.34.1/Response/Regular/PivotIntegral.lean) specializes the splitting to both alphabets.

## From this lattice to the limiting constant (mathematical argument)

Use $N$ vertices, $M=Nd$ slots, and $h$ non-self pairs. Denote the planted star law by $p$ and the port law by $\pi$. The unique self state has mass $\pi_0$, each oriented state in pair $j$ has mass $\pi_j$. At a symmetric count with self entry $2c_0$ and entries $c_j$ in both orientations of pair $j$, the ratio in Warning I (5) equals

$$
\frac{(M/2)!}{M!}
\frac{(2c_0)!}{c_0!}\pi_0^{-c_0}
\prod_j c_j!\,(2/\pi_j)^{c_j}.
$$

Indeed the independent edge orbit probabilities are $\pi_0,2\pi_j$, while the single ports use $\pi_0,\pi_j,\pi_j$. Symmetry and even total force even self count. For the empirical law $H$ in a fixed small neighbourhood of $\pi$, Stirling gives uniformly

$$
(1+O(1/M))\prod_j\sqrt{2\pi_{\rm circ}M H_j}\,
\exp\!\left[\tfrac M2 D(H\Vert\pi)\right],
$$

where $\pi_{\rm circ}=3.14159\ldots$ and $H_j=c_j/M$. For an empirical star law $s$ near $p$, its multinomial mass is
$$
(1+O(1/N))(2\pi_{\rm circ}N)^{-(|X|-1)/2}
\left(\prod_x s_x^{-1/2}\right)e^{-ND(s\Vert p)}.
$$

In the integer coordinates above, centre at $Np$ and divide counts by $\sqrt N$. The product prefactor is of order $N^{-r/2}$, exactly the cell volume in the free coordinates. On each bounded region the two exponents admit uniform quadratic expansions. On the fixed small neighbourhood the sum of the exponents is at most minus a positive constant times squared distance in these coordinates, by strict quadratic stability as in [Marked Pairings, §4](MARKED-PAIRINGS.md). Thus [the translated tail bound](LATTICE.md) applies. Outside the neighbourhood use the strict entropy gap and polynomial type bounds from Warning I. These statements also hold after fixing finitely many stars and removing finitely many designated pairs. In that case the free stars have total $N-O(1)$ and a bounded prescribed imbalance, and the unremoved slots on the fixed stars add a bounded displacement to the empirical port counts. These shifts vanish on bounded diffusive regions and give at worst $O(1)+O(\|u\|/\sqrt N)$ in the tail bound at scaled distance $\|u\|$. The separate probability of the prescribed matches and the weights of the fixed stars are retained as in the marked cycle calculation.

To evaluate the integral, first drop any one coordinate of the multinomial tangent space. The resulting Gaussian covariance has determinant $\prod_x p_x$ by the rank-one determinant identity. Our change from dropped-coordinate variables to free and imbalance variables has determinant of absolute value one, since adjoining the total coordinate to either transformation gives an integral isomorphism. The Gaussian integral along zero imbalance therefore equals the Gaussian density of the imbalance at zero times the conditional expectation of the port tilt.

In the centred port space use standardized count deviations $U_i=(C_i-M\pi_i)/\sqrt{M\pi_i}$. Write $A$ for the antisymmetric subspace, $K$ for the symmetric centred subspace, both of dimension $h$. The covariance is $S=I+(d-1)T$ in orthonormal coordinates. An imbalance divided by $\sqrt N$ is $\sqrt{2d\pi_j}$ times its standardized antisymmetric coordinate. Hence the imbalance density at zero times the limiting edge prefactor, with $N^{h/2}$ removed, is
$$
2^{-h/2}\det(S_{AA})^{-1/2}.
$$
The limiting tilt is $\exp(\|U_K\|^2/4)$. Its conditional expectation equals $\det(I_K-S_{K\mid A}/2)^{-1/2}$, allowing singular conditional covariance by diagonalization. Multiplying and taking the Schur complement gives
$$
\left[\det
\begin{pmatrix}
S_{AA}&S_{AK}\\
-S_{KA}&2I_K-S_{KK}
\end{pmatrix}\right]^{-1/2}
=\det(I-(d-1)RT)^{-1/2}.
$$
Here $R$ denotes reversal. This recovers the same constant without a conditional lattice limit theorem or a nonsingularity requirement on the full star port covariance. The asymptotic evaluation and its use for cycle moments still require formalization.
# Marked pairings: a star/edge local limit and cycle cancellation

The following local limit theorem decouples the global exponential-rate problem from the local lattice problem. Marks may be deterministic functions of an entire star, so the star covariance need not be nonsingular. Only the edge interaction on the allowed port states must be strictly positive.

## 1. Setting and result

Fix $d\ge3$ and a connected, nonbipartite simple graph of compatible colours, regular of degree $\ell$ on $s$ vertices. For each colour $i$ use an exchangeable, strictly positive probability law $\pi_i$ on ordered words of $d$ compatible colours, with uniform one-port law. Attach a deterministic mark to each port of a word by a permutation-equivariant rule. A directed port state is $a=(i,j,t)$: source colour, requested colour and mark. Retain exactly the marks attainable at $(i,j)$. Denote their conditional law by $p_{ij}$. Let $\pi$ be the law of a uniform source and one word at that source; its random port has law $\varpi_a=p_{ij}(t)/(s\ell)$.

For every compatible pair let $K_{ij}(t,u)=K_{ji}(u,t)>0$ satisfy
$\sum_u p_{ji}(u)K_{ij}(t,u)=1$. Define self-adjoint Markov operators on $L^2(\varpi)$ by
$$
 R_{(i,j,t),(j,i,u)}=p_{ji}(u)K_{ij}(t,u),\qquad
 T_{ab}=\Pr_\pi(\text{port 2}=b\mid\text{port 1}=a), \tag{1}
$$
with zero for nonreverse colour pairs in $R$. In particular $R$ need **not** square to one. Write $D=d-1$ and $\mathcal B=RT$.

On a uniform pairing of $N=dn$ labelled sockets, count compatible colourings with the product of the vertex weights $\ell^d\pi_i(\text{word})$ and the edge weights $K_{ij}(t,u)$. Call this count $Y$. One may restrict the centre profile to distance at most $n^{-3/10}$ per entry from uniform, or impose analogous empirical star restrictions about $\pi$. In two replicas use the product weights and the two separate restrictions, **not** a restriction on joint profiles. For a moment the alphabet, probabilities and operators are replaced throughout by their corresponding tensor powers, e.g. $\mathcal B_2=\mathcal B_1\otimes\mathcal B_1$. We assume the two type graphs satisfy the graph hypotheses, as holds for $K_k$, $k\ge3$.

Here is the global hypothesis to check in each moment. For any limiting empirical star law $\nu$ satisfying the restrictions, let $r_i$ be its centre law, $h_{ij}$ its average conditional request law, and $A_{ij}$ the conditional mark law among requests $i\to j$. Require $r_i h_{ij}=r_j h_{ji}$. For zero masses drop the associated terms. Set
$$
 \begin{split}
 \Phi_{ij}(A,B)&=\max_{\gamma\text{ coupling }A,B}
   \{\mathbb E_\gamma\log K_{ij}-D_{\rm KL}(\gamma\|A\otimes B)\},\\
 \mathcal F(\nu)&=-D_{\rm KL}(\nu\|\pi)
 +\frac d2\left[D_{\rm KL}(r\|U_s)+\sum_i r_i D_{\rm KL}(h_i\|U_\ell)
   +\sum_{ij}r_i h_{ij}\Phi_{ij}(A_{ij},A_{ji})\right].
 \end{split}\tag{2}
$$
Assume $\mathcal F(\nu)<0$ unless $\nu=\pi$. There $\mathcal F=0$, since the coupling $p_{ij}\otimes p_{ji}$ tilted by $K_{ij}$ has the correct marginals and $\Phi_{ij}=0$. A useful bound, directional in its two arguments, is
$$
 \Phi_{ij}(A,B)\le\sum_t A_t\log\sum_u B_u K_{ij}(t,u)
                 \le\log\sum_{t,u}A_t B_u K_{ij}(t,u). \tag{3}
$$
The first bound discards the opposite marginal constraint after conditioning on $t$.

**Theorem.** Assume (2) in both moments. On the nonconstant space in one replica, suppose all eigenvalues of $\mathcal B$ have modulus $<1/\sqrt D$ and no positive real eigenvalue is $\ge1/D$. Then through all $dn$ even, in the pairing model,
$$
 \mathbb E Y^b=(1+o(1))
 [s^n(\ell/s)^{N/2}]^b\,
 \det{}'(I-D\mathcal B_b)^{-1/2},\qquad b=1,2, \tag{4}
$$
where $s,\ell$ on the right are the one-replica parameters and the prime removes the constant. If the colour graph also contains a triangle, then on conditioning the graph to be simple, $Y>0$ with high probability. In particular, no additional integrality conditions on $n$ occur. The implicit error is for fixed data throughout.

## 2. An exact ratio of lattice probabilities

Use the notation of a single moment, absorbing all replicas into its alphabet. Let $C$ be the vector of port counts from $n$ iid stars of law $\pi$. Write $P_0$ for the law of counts in $N$ iid single ports of law $\varpi$, and $P_e$ for the law of the two endpoint counts added over $N/2$ iid ordered edges of law
$\mu(a,b)=\varpi_aR_{ab}$. Then
$$
 \frac{\mathbb E Y}{s^n(\ell/s)^{N/2}}
   =\mathbb E_{\pi^{\otimes n}}
       \left[\mathbf1_{\rm restrictions}\frac{P_e(C)}{P_0(C)}\right]. \tag{5}
$$
Indeed the marks and requests are fixed by the stars. For any given counts, a random socket permutation read in consecutive pairs has the same label law as iid ports conditional on those counts. On an allowed reverse pair the edge likelihood ratio relative to two iid ports is $s\ell K_{ij}$ and is otherwise zero. The vertex factors $s^n\ell^N$ give exactly (5).

The exponential cost in (5) at empirical star law $\nu$ is at most $\mathcal F(\nu)$. To see this, let $z_{ijt}=r_i h_{ij}A_{ij}(t)$. The denominator costs $ND_{\rm KL}(z\|\varpi)$ in negative log probability, up to $O(\log n)$. For the numerator minimize edge divergence from $\mu$ with averaged endpoint law $z$. One may symmetrize, giving both marginals $z$ and enforcing reversal. The chain rule gives the colour pair divergence $D_{\rm KL}(r\|U_s)+\sum r_iD_{\rm KL}(h_i\|U_\ell)$, plus the two mark marginal divergences and minus the average of $\Phi_{ij}$. After multiplication by $N/2$ and subtraction from the denominator cost the mark divergences cancel. The empirical stars cost $nD_{\rm KL}(\nu\|\pi)$. All alphabets are fixed; all type counts are polynomial in $n$. Equivalently work on the compact joint set of star and edge laws, using continuous entropies there. Thus outside any fixed neighbourhood of $\pi$ the contribution is exponentially negligible. This also applies to a fixed number of prescribed stars and ports as in §5: any limiting profile has the same constraints and fixed-size perturbations do not affect the exponential rate.

## 3. Reversal lattice and conditional limit

Use the centred Hilbert space $\mathcal H=L^2_0(\varpi)$; associate to counts $c$ the standardized vector
$$
 X_a=\frac{c_a-N\varpi_a}{\sqrt N\,\varpi_a}\in\mathcal H.
$$
The covariance operators in these coordinates for iid single ports, edges, and stars are respectively
$$
 I,\qquad E=I+R,\qquad S=I+DT .\tag{6}
$$
These follow by testing sums of a centred function, using exchangeability of ports in a star. Let $\mathcal A$ be the $h=s\ell/2$ dimensional space of antisymmetric colour-pair functions constant in the mark. It is exactly $\ker E$: an edge sum with zero variance requires opposite values on every admissible ordered edge and every mark choice. Write $\mathcal K=\mathcal H\ominus\mathcal A$. The condition $X\in\mathcal K$ means the integer differences $Y_{ij}=c_{ij*}-c_{ji*}$, one per unordered colour pair, all vanish.

Three lattice details matter.

1. For a single port the vector of differences is a signed coordinate vector. For one star it is a sum of $d$ such vectors with the same source. Both increment laws have support differences generating exactly the index-two sublattice of $\mathbb Z^h$ of even coordinate sum. For the single port this is immediate. For a star, a torus character constant over the support has phase factors $z_{ij}=z_{ji}^{-1}$; comparing words differing in one letter forces all factors at a given source equal. Connectedness and an odd cycle force all factors to be the same sign. Thus the annihilator has just two elements, proving the assertion. The total coset contains zero for every $N$ even. In particular $S_{\mathcal A\mathcal A}$ is positive definite.
2. Inside the equations of total mass and zero differences, the support differences of an iid edge generate the full integer tangent lattice. One can change a mark freely on either side, then move both endpoints from any one unordered colour pair to any other. These moves span exactly that lattice. The iid single-port law has full lattice at fixed total mass. Conditioning it on zero differences gives exactly the same tangent lattice as the edge law, with no residual index.
3. The full star counts need not have full lattice or full covariance. Write $\mathcal J=\operatorname{im}S$. The support differences generate a lattice of full rank in $\mathcal J$ in the fixed linear coordinates before division by $\sqrt N$. Its projection to $\mathcal A$ has rank $h$ by item 1. The kernel lattice has rank $\dim\mathcal J-h$ in $\mathcal J\cap\mathcal K$, by using the integer difference map. Only this actual lattice is used for star tail bounds.

For clarity, the local limit facts used below follow from finite-support Fourier inversion. In basis coordinates of the increment difference lattice the characteristic function has modulus below one away from zero on the torus. At zero expand it through second order and rescale, with a Gaussian majorant. This gives the usual Gaussian density times cell volume uniformly on bounded standardized sets, including translated cosets. For an upper or lower estimate of a point with $X=o(\sqrt N)$, tilt by the small real parameter setting the desired mean; it exists on the actual covariance support by the inverse function theorem. The same Fourier argument is uniform for small tilts. The rate has the Gaussian quadratic term plus $O(\|X\|^3/\sqrt N)$ by Taylor expansion. These statements concern feasible lattice translates; a zero numerator outside its lattice needs no upper estimate.

By item 1, the identical covolume factors cancel to give
$$
 \frac{\Pr_{\rm stars}(Y_{\cdot}=0)}{P_0(Y_{\cdot}=0)}
 \longrightarrow \det(S_{\mathcal A\mathcal A})^{-1/2}. \tag{7}
$$
Here $Y_\cdot$ denotes the vector of differences, not the weighted count. Conditionally on those differences being zero the star vector $X$ tends to a centred Gaussian on $\mathcal K$ of covariance
$$
 S_c=S_{\mathcal K\mathcal K}
      -S_{\mathcal K\mathcal A} S_{\mathcal A\mathcal A}^{-1}S_{\mathcal A\mathcal K}.
$$
One may see this by applying Fourier inversion only in the difference coordinates, leaving a fixed characteristic-function parameter on $\mathcal K$ scaled by $1/\sqrt N$. The two lattice peaks contribute equally and cancel after division by the probability of zero; integrating the limiting joint Gaussian characteristic function in the difference coordinates gives the displayed Schur complement. Equivalently restrict the joint lattice Gaussian in item 3 to the zero-difference slice and normalize. Its support is $\mathcal J\cap\mathcal K$, and its precision there is the restriction of $S^+$ as a quadratic form, with $+$ denoting the pseudoinverse.

By item 2 the conditional iid count law and edge law have a common cell volume. With $E_{\mathcal K}=E|_{\mathcal K}>0$ and $W=I_{\mathcal K}-E_{\mathcal K}^{-1}$, their ratio on bounded standardized sets is
$$
 \frac{P_e(c)}{P_0(c\mid Y_{\cdot}=0)}
 =(1+o(1))\det(E_{\mathcal K})^{-1/2}
    \exp(\langle X,WX\rangle/2) . \tag{8}
$$
For the iid law the conditional quadratic form is the identity on $\mathcal K$; the normalization follows by summing the lattice Gaussian over the slice.

## 4. Quadratic stability and constants

On $\mathcal H$, the determinant identity is
$$
 \det(I-DTR)=\det(S_{\mathcal A\mathcal A})\,\det(E_{\mathcal K})
       \det(I_{\mathcal K}-S_cW). \tag{9}
$$
In fact $I-DTR=E-SR$, and $R|_{\mathcal A}=-I$. Taking the Schur complement of its $\mathcal A\mathcal A$ block gives $E_{\mathcal K}-S_cR|_{\mathcal K}$, proving (9).

The Gaussian integral in (8) is finite. Replace $S$ by $S(t)=I+tDT$, $0\le t\le1$, and take the corresponding Schur complements. All $S(t)$ are positive semidefinite by convexity, with positive definite $\mathcal A\mathcal A$ block. In (9) the left side becomes $\det(I-tDTR)$ and is nonzero: for one replica this is the positive-real-eigenvalue assumption, and in two replicas each new nonconstant eigenvalue is either an old one or a product of two old nonconstant eigenvalues. Thus $I-S_c(t)^{1/2}W S_c(t)^{1/2}$ stays nonsingular. It is positive at zero by $I-W=E_{\mathcal K}^{-1}>0$ and hence positive throughout by continuity. At $t=1$ this gives strict positivity of $\langle X,S^+X\rangle-\langle X,WX\rangle$ on the nonzero vectors of $\mathcal J\cap\mathcal K$.

Here is a tail justification for using the Gaussian integral. In a sufficiently small fixed neighbourhood of the mean, the conditional star mass at any point of the zero-difference lattice is bounded by
$$
 C N^{-(\dim\mathcal J-h)/2}
 \exp[-\langle X,S^+X\rangle/2+\epsilon\|X\|^2]
$$
by the tilted estimate of §3 and (7). The ratio in (8) is bounded there by $C\exp[\langle X,WX\rangle/2+\epsilon\|X\|^2]$. Choose $\epsilon$ below one quarter of the strict quadratic margin. The product has uniformly negligible tails as $\|X\|\to\infty$ by Gaussian summation on the lattice in item 3. Its translate may vary with $n$, without affecting the bound. Outside the fixed neighbourhood use (2) and §2. The empirical star and centre restrictions can be dropped inside any bounded standardized window: failure of a separate restriction has probability at most $C\exp(-c n^{2/5})$ by bounded differences under iid stars, and conditioning on zero differences costs only a polynomial. Combining (7), (8), the conditional Gaussian expectation and (9) proves (4), since $TR$ and $RT$ have the same characteristic polynomial.

## 5. Simple conditioning

For a fixed union of specified socket cycles on distinct vertices, with $j$ prescribed edges in total, first draw the stars on those vertices. The factor for the prescribed pairings is $\prod_{a=1}^j(N-2a+1)^{-1}$ in the original pairing, and the specified port pairs must be reverse-compatible. In the normalized expression (5), each such pair instead of entering the residual lattice ratio contributes its likelihood
$$
 \frac{\mu(a,b)}{\varpi_a\varpi_b}
   =\frac{R_{ab}}{\varpi_b}
   =s\ell\,\mathbf1_{\rm reverse}K_{ij}(t,u)
$$
in addition to the pairing probability. The residual ratio uses $N-2j$ ports, the remaining iid stars and a bounded number of fixed ports. Equations (7)–(9) and the tail argument are unchanged: the translated parity is correct because the total residual count is even, bounded offsets vanish in standardized coordinates, and the fixed-dimensional lattice upper bounds are uniform in the finitely many offsets. The normalized residual expectation is therefore $(1+o(1))$ times the same determinant factor. This argument gives a bounded factor also for arbitrary fixed overlapping prescriptions.

At a cycle vertex the two designated port states have joint law $\varpi_a T_{ab}$. Multiplying edge likelihoods and summing the port states thus gives $\operatorname{tr}(\mathcal B^j)$ on a single cycle of length $j$ and the product on a disjoint union. The ordinary pairing counts of cycles of length $j$, including loops and double edges for $j=1,2$, converge jointly for finitely many lengths to independent Poisson variables of means $\lambda_j=D^j/(2j)$. Indeed on $j$ distinct vertices there are $(n)_j[d(d-1)]^j/(2j)$ choices of an unoriented socket cycle; factorial products with overlapping distinct cycles have more edges than vertices and are negligible by the pairing probability. The same argument under $Y$-bias gives means $\lambda_j(1+\delta_j)$ with $\delta_j=\operatorname{tr}(\mathcal B_1^j)-1$. Only the loop trace vanishes when the colour graph is complete on at least three vertices: all word and allowed edge weights are positive, and each closed compatible colour walk can be realized with two specified ports at its successive vertices. More generally the same conclusion holds whenever closed walks of all lengths $j\ge2$ exist; **we include that condition for the simple-graph conclusion**. Even closed walks always exist; a triangle supplies all odd lengths from three on.

By tensoring and cancelling the single-replica determinants in (4),
$$
 \lim_n\frac{\mathbb E Y^2}{(\mathbb E Y)^2}
   =\exp\left(\sum_{j\ge1}\lambda_j\delta_j^2\right).
$$
Here the log series needs expansion only on the products of two nonconstant modes, where it converges absolutely by the spectral hypothesis. This equality implies the usual small-subgraph conditioning conclusion directly: project $Y/\mathbb E Y$ onto bounded functions of finitely many cycle counts. The limiting Poisson likelihood for the first $J$ counts is
$\prod_{j\le J}e^{-\lambda_j\delta_j}(1+\delta_j)^{Z_j}$,
whose squared norm is $\exp(\sum_{j\le J}\lambda_j\delta_j^2)$. Truncate the counts to finite boxes before passing to limits, then let the boxes and $J$ grow. The preceding second-moment equality makes the residual squared norm arbitrarily small. The limiting likelihood martingale converges in $L^2$ and is strictly positive when loops and doubles are absent: the log tail converges by $\sum\lambda_j\delta_j^2<\infty$, Taylor expansion and independence. Approximation by the finite likelihoods now gives $\Pr(Y=0,\ \text{simple})\to0$, and simplicity has a positive limiting probability. This proves the theorem.

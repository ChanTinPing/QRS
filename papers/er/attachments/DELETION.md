# Deletion by summing first failures

This alternative to the energy transfer in [Appendix B](WINDOW-TRANSFER.md) works directly with a fixed number of independent loopless edge arrivals. It uses the [three-colour query](PROBES.md). The device is to integrate the cost of a prescribed deletion against the **difference** of two successive survival probabilities. It gives the transfer needed for the lower bound without a concentration theorem for the transition time.

Throughout, $q\ge3$, each arrival is a uniform ordered pair of distinct vertices on $[n]$, and repeated arrivals are allowed. Take $n\ge3$, $B>0$ and an integer horizon $1\le M\le Bn$. Write $X_j(m)$ for the indicator that the first $m$ edges admit a proper colouring after deleting at most $j$ vertices, and $Y_j(m)$ for the same test after first deleting a specified vertex $v$ for free. Use a common stream even for arrivals beyond $M$.

## 1. One prescribed vertex

Set $\alpha=498/480$. We prove, uniformly in $v,j,n$ and integers $0\le r\le M$,
$$
 \sum_{m=0}^{M-1}\Pr\big(X_j(m)=0,\ Y_j(m+r)=1\big)
 \ \le\ C_B(1+r)^{1-\alpha}. \tag{1}
$$
[The Lean theorem](../../../lean/lean-4.34.1/Response/ER/Gap.lean) proves (1) for $1\le r\le M$ with $r^{1-\alpha}$ in place of $(1+r)^{1-\alpha}$. The constant is uniform in the colour set. The case $r=0$ follows by adding at most one, since the base fails for the first time at most once. This sums delays over possible prefix lengths. The deletion set for $Y_j$ may depend on the entire prefix through $m+r$.

Expose the positions of star edges incident to $v$ in the prefix of length $m$, and the labels of all other edges in that prefix. The $k$ star neighbours remain independent uniform labels outside $v$. Let $F$ be all partial colourings with $v$ deleted and at most $j$ further deletions, proper on the exposed edges. Write $H_u(F)$ for the probability this family remains nonempty after $u$ fresh arrivals. Then $H_0$ is the nonemptiness indicator. If $X_j(m)=0$, every member of $F$ must see the three specified colours on the neighbour tuple. A missing colour would give an extension to $v$.

For the query lemma use the uniform law on **all** $n$ vertices. Forcing $v$ to be deleted ensures that a test meeting it does nothing. By restricting the $u$ iid tests to the event of no loops,
$$
 S_u(F)\ge (1-1/n)^u H_u(F)\ge e^{-2B} H_u(F)\qquad(0\le u\le M).
$$
The [formal proof](../../../lean/lean-4.34.1/Response/ER/Prescribed.lean) proves the comparison recursively and restores the prescribed vertex with a missing colour. The neighbour tuple itself is conditioned to avoid $v$, at a cost of at most $(1-1/n)^{-k}\le e^{2B}$. Let $D$ denote the conditional probability of failure of $X_j(m)$. For sufficiently large $u$ put $x=u^{1/480}$. Whenever $H_u(F)\ge e^{2B-x}$ and $k\le x$, [the finite estimate](../../../lean/lean-4.34.1/Response/ER/Three.lean) gives $D\le4e^{2B}u^{-\alpha}$. If $k>x$, the elementary bound $1\le2^{k-x}$ suffices. Thus on this large-survival part,
$$
 D\le C_B 2^k(1+u)^{-\alpha}.
$$

On the remaining part, $H_u(F)\le e^{2B-x}\le1/2$ for large $u$. Hence $H_u(F)\le2e^{2B-x}(H_0(F)-H_u(F))$, also valid for an empty family. Combining, with a larger constant to absorb all small $u$, gives
$$
 D(H_u-H_{u+1})\le C_B\big[
 2^k(1+u)^{-\alpha}(H_u-H_{u+1})
 +(1+u)^{-1-\alpha}(H_0-H_u)\big]. \tag{2}
$$
The same inequality holds with $H_u$ in place of $H_u-H_{u+1}$ on both sides, retaining $H_0-H_u$ in the last term.

Average (2) and sum over $m<M$ for fixed $u$. Future edges are independent of the prefix. The first difference on the right pays only when $Y_j$ fails for the first time at $m+u+1$. This happens for at most one $m$. The weight $2^k$ is at most $2^{K_M}$ where $K_M$ counts all star arrivals through $M$ and $\mathbb E2^{K_M}=(1+2/n)^M\le e^{2B}$. The second difference pays for at most $u$ possible prefixes. Thus the sum is $O_B((1+u)^{-\alpha})$. For the terminal version at $u=M$ the first term may pay $M$ times, giving $O_B((1+M)^{1-\alpha})$. Summing over $r\le u<M$ and adding this terminal version gives (1) by telescoping. In particular, no assertion about the star law conditional on a random failure time is needed.

### A calculation with operators

The same summation can be checked using only functions of $F$. If $L$ is the one-arrival operator for the base, put $p=2/n$. Weighting a star by 2 replaces $L$ by $L+pI$. Set $W=L+pI$. Then $H_{u+1}=LH_u$, $0\le H_u\le1$, and
$$
 \sum_{m<M} W^m(H_u-H_{u+1})+W^M H_u
 = H_u + p\sum_{m<M} W^mH_u
 \le (1+p)^M.
$$
The equality telescopes using $I-L=(I-W)+pI$. The inequality follows by induction since $W^mH_u\le(1+p)^m$. The unweighted sum of $L^m(H_0-H_u)$ is at most $u$, by telescoping in $u$ first. The [two sums](../../../lean/lean-4.34.1/Response/ER/Shift.lean) need neither a path space nor a filtration. [The integrated bound](../../../lean/lean-4.34.1/Response/ER/Delay.lean) takes the prefix estimate as an input and includes the terminal term. [The splitting lemma](../../../lean/lean-4.34.1/Response/ER/Mixture.lean) expands only the next arrival. It applies when star and ordinary edge additions commute. The two base tests it needs are $H_u$ and $H_u-H_{u+1}$, both unchanged by previously added star edges. The query is made only on graphs without edges incident to $v$. The [non-star transition](../../../lean/lean-4.34.1/Response/ER/Edges.lean) preserves this restriction.

## 2. A freely chosen deletion set

Let $A_i=\sum_{m<M}\mathbb E X_i(m)$. On $X_i(m+r)=1$, $X_{i-1}(m)=0$, each of the $i$ vertices in a witnessing deletion set at $m+r$ can be prescribed for free with $i-1$ further deletions. Enlarge a smaller set if needed. Sum over prescribed vertices and use (1). Shifting the sum of $X_i$ costs at most $r$, so
$$
 A_i-A_{i-1}\le r+C_B(n/i)(1+r)^{1-\alpha}.
$$
Choose $r=\lceil(n/i)^{1/\alpha}\rceil$ if at most $M$, otherwise use $A_i-A_{i-1}\le M$. Summing for $1\le i\le j\le n$ gives
$$
 A_j-A_0\le C'_B n(j/n)^{1-1/\alpha}.
$$

If $0\le a<b\le M$ are integers, then
$$
 (b-a)\Pr(X_0(a)=0,\ X_j(b)=1)\le A_j-A_0 .
$$
The [transfer theorem](../../../lean/lean-4.34.1/Response/ER/Optimal.lean) proves this comparison of marginal probabilities with $1-1/\alpha=3/83$. The proof uses [the number of possible prescribed vertices](../../../lean/lean-4.34.1/Response/ER/Deletion.lean) and [the shift of the horizon](../../../lean/lean-4.34.1/Response/ER/Times.lean). It keeps the same graph during every choice of deletion set.

Every colouring with at most $j$ monochromatic edges gives $X_j=1$ by deleting one vertex per conflict. Hence a sublinear number of conflicts in probability at $b$ suffices for proper colourability with high probability at $a$ whenever the gap is at least a fixed positive multiple of $n$. The comparisons to other graph laws are in [Appendix B, §5](WINDOW-TRANSFER.md).

## 3. From a rare success to a typical one

The second moment in ER III concerns a list of $m$ pairs with all endpoints drawn independently, **including loops**. Denote this law by $Q_m$ and the loopless law used above by $P_m$. Let $E$ be the least number of vertices one must delete to obtain a proper colouring. A loop forces deletion of its vertex. Repeated edges do not alter $E$. A colouring with at most $r$ conflicts certifies $E\le r$.

For $0\le s\le1$, $z=1+s$, the following [finite comparison](../../../lean/lean-4.34.1/Response/ER/Tails.lean) handles the change of law and the two tails at once.
$$
 z^j P_m(E>j) Q_m(E\le r)
 \le z^r (1+1/n)^m(1+s^2)^m. \tag{3}
$$

Here is a proof. On adding any edge $E$ increases by either zero or one. For a starting graph $G$ let $f,g$ be the expectations of $z^E,z^{-E}$ after $t$ loopless arrivals. When a new edge is inserted in $G$, write $f'=f+a$, $g'=g-b$ for these two expectations. The same $t$ future arrivals work on both graphs, so $0\le a\le sf$, $0\le b\le sg$. Average over the inserted loopless edge:
$$
 \mathbb E f'\,\mathbb E g'
 \le \mathbb E(f'g')+\mathbb E(ab)
 \le \mathbb E(f'g')+s^2 fg .
$$
Initially $fg=1$. Induction gives $fg\le(1+s^2)^t$ uniformly in $G$ by the [reciprocal moment estimate](../../../lean/lean-4.34.1/Response/ER/Reciprocal.lean).

For any such $g$, a loop contributes at most $g(G)$, whereas the average for a loopless arrival is at least $g(G)/2$. The independent-endpoint update is therefore at most $1+1/n$ times the loopless update on $g$. Successive replacement gives the factor $(1+1/n)^m$ in (3), see [the change of law](../../../lean/lean-4.34.1/Response/ER/Raw.lean). Finally $z^j\mathbf1_{E>j}\le z^E$ and $\mathbf1_{E\le r}\le z^r z^{-E}$.

For $B,\epsilon>0$ take $s=\min(1,\epsilon/(8B))$ and $\delta=\epsilon s/16$. If $m\le Bn$, $r\le\epsilon n/4$ and $j\ge\epsilon n$, then
$$
 Q_m(E\le r)\ge e^{-\delta n}
 \quad\Longrightarrow\quad
 P_m(E>j)\le e^{B-\delta n}.
$$
Use $\log(1+s)\ge s/2$ and $\log(1+s^2)\le s^2$ in (3). This is [amplify](../../../lean/lean-4.34.1/Response/ER/Amplify.lean). The input may already have a vanishing fraction of conflicts.


Combining (1)–(3), [fewer](../../../lean/lean-4.34.1/Response/ER/Fewer.lean) gives the following uniform implication. For any $B,\gamma,\eta>0$ there are $\epsilon,\delta>0$ and $N$ such that for all $n\ge N$, every number of colours at least three, and all integers $a,b,r$ with $b\le Bn$, $b-a\ge\gamma n$ and $r\le\epsilon n$,
$$
 Q_b(E\le r)\ge e^{-\delta n}
 \quad\Longrightarrow\quad
 P_a(E=0)\ge1-\eta.
$$
Choose the intermediate deletion budget $\lceil 4\epsilon n\rceil$ and take $\epsilon$ small before increasing $N$. This form needs no assumptions on the rate of the two sublinear losses in the pruned count.


## 4. Back to the binomial graph

Let the target density be $d\ge0$. Take constants $d/2<q<c$ in units of edges per vertex and suppose the rare event in §3 can be realized with $cn\le b\le Bn$ for each pair of tolerances, eventually in $n$. Apply §3 with $a=\lceil qn\rceil$.

Choose $d<t<2q$. For all sufficiently large $n$, $d/n\le 1-e^{-t/n}$ by $e^{t/n}\ge1+t/n$. Consider the same Poisson transform as in [the upper bound](SURVIVAL.md). Write $\rho=1-1/n$, $\lambda=nt/2$ and $p_i=P_i(E=0)$. A loop prevents proper colouring, so $Q_i(E=0)=\rho^i p_i$ exactly. The [fixed-power identity](../../../lean/lean-4.34.1/Response/ER/RawPower.lean) and the identity for the ordinary simple graph give
$$
 \sum_i e^{-\lambda}\frac{\lambda^i}{i!}\rho^i p_i
 =e^{-t/2}\Pr(G(n,1-e^{-t/n})\text{ is colourable}).
$$
For $z>1$, $p_a\le p_i+z^{i-a}$ for all $i$, by monotonicity when $i\le a$. Sum with the same weights, cancel $e^{-t/2}$, and use $\rho\le1$ in the error to obtain
$$
 p_a\le\Pr(G(n,d/n)\text{ is colourable})
     +\exp\big(nt(z-1)/2-a\log z\big).
$$
Since $\log z\ge1-1/z$, any $1<z<2q/t$ makes the last term exponentially small. This [comparison](../../../lean/lean-4.34.1/Response/ER/BinLower.lean) proves the [binomial transfer](../../../lean/lean-4.34.1/Response/ER/Binomial.lean). In particular the formal input allows the number $b$ of pairs and the deletion allowance to depend on both tolerances.

# A shorter all-colours query lemma

This note gives an alternative to §§1–3 of [Window Transfer](WINDOW-TRANSFER.md). It uses a survival probability as the state of an adaptive search. The proof below does not require hypergraph containers, a random matching or a concentration bound for the maximum codegree of a sampled relation.

## 1. What makes a position expensive to reject?

Use the partial maps and the independent pair tests of the appendix. For any family $F$, let $S_m(F)$ be the probability that some member survives $m$ independent tests. Set $S_0(F)=\mathbf1_{F\ne\varnothing}$. Write $F_x$ for those members that do **not** have a specified hard colour $i$ at $x$, so a deletion is allowed.

For $m\ge1$ and $S=S_m(F)>0$ let
$$
 B=\{x:S_{m-1}(F_x)< S/(4m)\},\qquad \rho=\mu(B).
$$
Then
$$
 S\le(1-\rho^2)^m+2m\int_B S_{m-1}(F_x)\,d\mu(x)
 \le e^{-m\rho^2}+S/2. \tag{A}
$$
Indeed, if a test has both endpoints in $B$ and a map survives, the map avoids $i$ at one of these endpoints. Delete that test. For each of its two possible orientations the other $m-1$ tests are independent of the distinguished endpoint. Drop the condition on the other endpoint and take a union bound over the $2m$ choices. The same reasoning works for equal labels and for partial maps.

Start with $\mathcal U$ and budget $t$. Inspect $N<t$ independent auxiliary labels, one after another, using the current $F,m$ to recompute $B$. Reject a label in $B$ without changing $F$. Otherwise retain it and replace $F$ by $F_x$. In both cases subtract one from $m$. All decisions depend only on the auxiliary labels seen so far. No actual test from the definition of $S_m$ is revealed.

At each step $S_m(F)$ decreases by at most a factor $4t$, since dropping a test only helps when $F$ is unchanged. Hence the final family is nonempty. Every retained position avoids $i$ in every member of that family. By (A), the conditional probability of rejection at any step is at most
$$
 \delta=\sqrt{\frac{\log(2/S_t(\mathcal U))+N\log(4t)}{t-N}}. \tag{B}
$$

## 2. A finite inequality for any relation

Let $H\subseteq X^\ell$ be any relation such that each tuple sees $i$ under every member of $\mathcal U$. Write $a=\mu^\ell(H)$ and let $P_j$ bound the conditional completion mass of $H$ after fixing any $j$ positions to arbitrary labels. The bound $P_j=1$ is always allowed.

Arrange the auxiliary labels in $\ell$ rows of $K$ positions each, $N=\ell K$. For each realized array let $Z$ be the fraction of the $K^\ell$ transversals whose tuple belongs to $H$. At position $v$ let $d_v$ be the fraction of **all** transversals that both use $v$ and belong to $H$. If $D$ is the set of rejected positions, every transversal counted by $Z$ meets $D$. Otherwise a final surviving map would avoid $i$ throughout that tuple. Two applications of Cauchy–Schwarz give
$$
 a^2=(\mathbb E Z)^2
 \le \mathbb E|D|\ \mathbb E\sum_v d_v^2
 \le \ell K\delta\,\mathbb E\sum_v d_v^2 .
$$

Draw two independent uniform transversals. The last sum counts the expected number of shared **positions**, with both membership indicators inserted. For an exact set of $j$ common rows the probability of this index pattern is at most $K^{-j}$. Condition on the labels of the first transversal. All fresh positions of the second remain independent with law $\mu$, so the joint hit probability is at most $aP_j$. Accidental equality of sampled labels at different positions causes no difficulty. This proves, also for $a=0$,
$$
 \boxed{\displaystyle a\le \ell\delta \sum_{j=1}^{\ell}
      j\binom{\ell}{j} K^{1-j} P_j.} \tag{C}
$$
The argument uses the same array for the adaptive rejections and the transversal counts. There is no independence assumption between $D$ and the $d_v$.

## 3. Three named colours

Suppose $H$ consists of tuples seeing all $r$ named colours under every map. Fix $q$ and $\ell\le L\log t$. For every $A<a_r$ the implication
$$
 a\ge t^{-A}\quad\Longrightarrow\quad S_t(\mathcal U)\le e^{-t^c}
$$
holds for all large $t$ and some $c>0$ depending on $A,L,q$, with
$$
 a_1=1/2,\qquad a_2=3/4,\qquad a_3=17/16.
$$
The intermediate two-colour exponent here is weaker than in the appendix. The three-colour exponent is stronger than the $31/30$ needed there.

Work by induction and assume $S_t(\mathcal U)>e^{-t^c}$. For each fixed set of $j<r$ positions and their labels, remove one named colour from the list per position. At a position with label $x$, the branch indexed by $z$ consists of the maps for which $x$ avoids every remaining named colour other than $z$. These branches cover the current family, even for a deletion. Keep the branch with greatest survival probability and remove $z$ from the list. Each step costs a factor of at most three by the union bound. The final branch has survival probability at least $S_t(\mathcal U)/3^j$ and misses the same $r-j$ named colours at those positions. Every completion in $H$ sees those missing colours under every map of the branch. By the preceding induction cases, $P_j\le t^{-b_{r-j}}$ for any fixed $b_{r-j}<a_{r-j}$, taking $c$ smaller than the finitely many preceding tail exponents. The bound is uniform, and no union bound over labels is used.

For $r=1$ take $K=1$. The sum in (C) with this choice should **not** be estimated by the displayed binomial majorant for growing $\ell$. The two transversals coincide identically, so $\mathbb E\sum_v d_v^2=\ell a$. Thus $a\le\ell^2\delta=t^{-1/2+c/2+o(1)}$ as an upper bound.

For $r=2,3$ take $K=\lceil t^\beta\rceil$, with $c<\beta$. Then $\delta\le t^{-(1-\beta)/2+o(1)}$. Terms $j\ge r$ in (C) contribute at most $t^{-(r-1)\beta+o(1)}$ inside the sum, by the geometric series with ratio $\ell/K$. The attainable exponents are as follows, up to arbitrarily small fixed losses in the preceding cases.

| $r$ | $\beta$ | contribution from (B) | contribution from the sum in (C) | total |
|---|---|---|---|---|
| 2 | $1/2$ | $1/4$ | $\min(1/2,1/2)$ | $3/4$ |
| 3 | $3/8$ | $5/16$ | $\min(3/4,1/2+3/8,2\cdot3/8)$ | $17/16$ |

Choose the preceding exponents sufficiently close to their endpoints and then $c$ sufficiently small. In each case the upper bound on $a$ is strictly smaller than $t^{-A}$ for large $t$, a contradiction. If $\ell<r$ the initial relation is empty for a nonempty family.

This argument concerns the iid pair test. At a prescribed deletion the underlying arrival process must still be loopless, as in [§4 of the appendix](WINDOW-TRANSFER.md). The proof does not condition on the future of that process.


## 4. The finite estimates in Lean

The [adaptive lemma](../../../lean/lean-4.34.1/Response/ER/Adaptive.lean) uses a minimizing map for each filled array. Its number of positions of colour $i$ is no greater than the number rejected by the procedure. The proof implements the comparison one coordinate at a time. This avoids storing the history.

The [array inequality](../../../lean/lean-4.34.1/Response/ER/Array.lean) keeps the exact expectation of $M P_M$, with $M$ the number of matching rows. For each row $u$ of a subset $R$, condition on matching there, leaving the match count $M_{R\setminus\{u\}}$ on the other rows unchanged. Then
$$
 \mathbb E[M_R P_{M_R}]
 = K^{-1}\sum_{u\in R}\mathbb E[P_{1+M_{R\setminus\{u\}}}].
$$
Apply this [identity](../../../lean/lean-4.34.1/Response/ER/Peel.lean) recursively with $P_{1+m}\le a+mQ_m$. Writing $h=\ell/K$ gives the following successive bounds on $a_H=\mu^\ell(H)$, with the width and $\delta$ chosen anew at each step.
$$
 \ell^2\delta,\qquad
 \ell^2\delta(P_1+h),\qquad
 \ell^2\delta\big(P_1+h(P_2+h)\big).
$$
[Conditioning](../../../lean/lean-4.34.1/Response/ER/Condition.lean) and the [three layers](../../../lean/lean-4.34.1/Response/ER/Palette.lean) hold for any finite law and for any function taking values in $[0,1]$ supported on the forced tuples. The estimates have no dependence on the number of other colours.


### One explicit choice

Let $t=x^{480}$ be an integer, $x\ge18$, $\log(4t)\le x$ and $\ell\le x$. If $S_t(\mathcal U)\ge e^{-x}$, every relation forcing three prescribed colours has mass at most $4x^{-498}$. This is [three_colours](../../../lean/lean-4.34.1/Response/ER/Three.lean). The exponent $498/480$ strictly exceeds $31/30$.

The following choices work, where each survival floor applies to the family **at that stage**, after fixing positions.

| Named colours | Survival floor | $K$ | $\delta$ | Mass bound |
|---|---|---|---|---|
| 1 | $e^{-x}/9$ | 1 | $x^{-238}$ | $x^{-236}$ |
| 2 | $e^{-x}/3$ | $\lceil x^{240}\rceil$ | $x^{-118}$ | $2x^{-352}$ |
| 3 | $e^{-x}$ | $\lceil x^{180}\rceil$ | $x^{-148}$ | $4x^{-498}$ |

Indeed, for $K\le 2x^p$ and $\delta=x^{-q}$ with $2q+p+4=480$, we have $N=\ell K\le2x^{p+1}\le t/2$ and
$$
 (t-N)\delta^2\ge4x^{p+2},\qquad N\log(4t)\le2x^{p+2}.
$$
Since $18\le e^x$, the [budget inequality](../../../lean/lean-4.34.1/Response/ER/Parameters.lean) $2e^{-(t-N)\delta^2}(4t)^N\le e^{-x}/9$ follows. The table now follows by successive substitution. The Lean statement uses this finite choice. The limiting exponents in §3 are given by the separate argument there.

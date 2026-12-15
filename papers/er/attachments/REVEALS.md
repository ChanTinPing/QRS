# Alternating reveals across one edge

We give a direct proof of [ER V (13)](ER-BUDGET.md). It works for ordered trees, with no invariance assumption on a field under reordering. The same argument applies to every offspring law coming from a degree distribution by size bias.

Let the root degree $D$ have mean $d>0$ and finite variance $v$. Conditional on the degree, give the root independent branches. At each newly reached vertex draw the size-biased degree, put the back socket uniformly in its row and generate the remaining branches independently by the same rule. A depth-one half-tree records the degree and the back position. Depth zero records nothing.

Use two inner products. At a root take the ordinary expectation. At an oriented edge take **$d$ times** the expectation under two independent such half-trees $A,B$. This is exactly the expectation of the sum over all root sockets. Indeed each degree-$j$ vertex appears with probability $j\Pr(D=j)/d$ and the selected position is uniform among its $j$ sockets. In the edge space, $F$ reads a root field $f$ at the $A$ end and $G$ reads $g$ at the $B$ end. Put $\bar f=\mathbb E[D f]/d$ and likewise for $g$.

For square-integrable vector fields supported on degrees at most $K$, we claim
$$
 \left|\langle F,G\rangle_e-d\langle\bar f,\bar g\rangle\right|
 \le 2\sqrt K\,\|f\|_r\|g\|_r.                                      \tag{1}
$$

## Which reveal can have a large effect?

First take finite-radius fields. Write $A_t,B_t$ for the depth-$t$ information. Starting with no information, alternate
$$
 (A_{t-1},B_{t-1})\longrightarrow (A_t,B_{t-1})
 \longrightarrow (A_t,B_t).
$$
Let $p$ be the sum of the changes of the conditional expectation of $F$ at the **second** arrows and $q$ the corresponding sum for $G$ at the **first** arrows. These are orthogonal projections on two mutually orthogonal groups of martingale differences. After sufficiently many rounds the fields are known. In particular, writing $X=F-\bar f,\ Y=G-\bar g$,
$$
 X-p\perp Y-q,\quad X-p\perp p,\qquad
 \langle X,Y\rangle_e=\langle p,Y\rangle_e+\langle X-p,q\rangle_e .
$$

The key inequalities are
$$
 \|p\|_e\le\|f\|_r,\qquad \|q\|_e\le\|g\|_r.                         \tag{2}
$$
To prove the first, return to a root with degree $j$ and branches $B^1,\ldots,B^j$. Evaluate $p$ at each socket $i$ with $B=B^i$. At round $t$ its increment depends on the degree, the socket index, all branches through depth $t-1$, and the extension of **only** branch $i$ to depth $t$. Given the degree and those depth-$(t-1)$ histories, it has mean zero. Different sockets therefore have orthogonal increments in the same round, by conditional independence. Different rounds are orthogonal by conditioning just before the later layer. This argument uses the back position to recover the order of the other branches.

For $q$ at the other root the first arrow knows only the other branches through depth $t-2$ for $t\ge2$. Its conditional mean stays zero after extending those branches to depth $t-1$, by independence. At $t=1$ it sees only the new branch, independent of the root degree and other branches. This gives exactly the same orthogonality.

Consequently the sum $Sp$ over all sockets satisfies
$$
 \|Sp\|_r^2=\|p\|_e^2,\qquad
 \langle f,Sp\rangle_r=\langle F,p\rangle_e=\|p\|_e^2 .
$$
Cauchy proves (2), also at zero norm. This is where the sum over potentially many sockets costs **no degree factor**. Now $\|X\|_e^2\le\mathbb E[D\|f\|^2]\le K\|f\|_r^2$ and similarly for $Y$. Applying Cauchy to the two cross terms gives (1). For general fields, condition on increasing finite root neighbourhoods including the degree. The bounded degree support persists, so root $L^2$ convergence implies edge $L^2$ convergence and (1) passes to the limit.

## Removing the degree bias

We have $\|\bar f-\mathbb E f\|\le\sqrt v\,\|f\|_r/d$ by subtracting $d$ from $D$. Thus replacing the means in (1) by the ordinary root means adds at most
$$
 (2\sqrt v+v/d)\|f\|_r\|g\|_r .
$$
For Poisson degrees and $K=2d$, this proves (13) with constant $2\sqrt2+3$ when $d\ge1$. For constant degree there is no correction. The fields may include conditional distributions given the entire unmarked tree. The argument concerns independent branches of that tree and requires no conditional independence between two warning assignments.

### Lean scope

[EdgeOrth](../../../lean/lean-4.34.1/Response/ER/EdgeOrth.lean) and [Alternate](../../../lean/lean-4.34.1/Response/ER/Alternate.lean) prove the inner product argument in (1)–(2) from the socket identities, orthogonality of the increments and degree bounds. The statement allows the socket sum to be restricted to degrees at most $K$. Its squared norm can only decrease and the pairing with the original field is unchanged. This yields a finite slot set even with unbounded degrees.

[OneLayer](../../../lean/lean-4.34.1/Response/ER/OneLayer.lean) proves the cross-slot orthogonality for a finite independent array of seeds. A new seed may encode all the choices in a branch at the current depth. The conditional expectation before revealing it is a finite average over hidden coordinates. The increment may use any subset of earlier layers but must hide the other current seeds and all later ones. Constructing the alternating conditional expectations on the random tree and verifying the hypotheses there remain separate formalization work.

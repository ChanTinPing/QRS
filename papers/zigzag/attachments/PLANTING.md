# Independent replacement by planting one label

This argument shortens the graph comparison in [Zigzag III §1](INCOMPATIBLE-INSERTIONS.md). It gives the covariance itself as the price of a pair. For the unsmoothed logarithm it also gives a direction of comparison.

## Finite model

Let $T(X)$ be the set of present labels in a finite random environment, with marginal probabilities $p_i$. Suppose that for each $i$ there is a planting $X^{(i)}$ coupled with $X$ so that
$$
  T(X)\subseteq T(X^{(i)}),\qquad
  \mathbb E[\mathbf1_{\{i\in T(X)\}}g(X)]=p_i\mathbb E[g(X^{(i)})].
$$
The second identity, valid for all tests $g$, is the usual size-bias identity. In the uniform simple graph plant an independent vertex set by erasing every edge inside it. All remaining edges retain their original law. Other available labels can only be added. Two labels can interact only when their tests share an edge.

Let $J$ be the independent family of the same marginals. For a function $f$ of the set of available labels let $\Delta_i f(A)=f(A\cup\{i\})-f(A)$. For each distinct pair fix symmetric upper bounds
$$
 \Delta_j\Delta_i f(A)\le d_{ij}
$$
for backgrounds $A$ missing both labels. We only need this when planting $i$ can add $j$. Then
$$
 \mathbb E f(T)-\mathbb E f(J)
    \le \sum_{i<j}d_{ij}\operatorname{Cov}(\mathbf1_{i\in T},\mathbf1_{j\in T}).       \tag{1}
$$
If the bounds hold in absolute value, so does (1).

**Proof.** Keep a set $S$ of other real labels. Write $A=S\cap T(X)$ and $A'=S\cap T(X^{(i)})$. Replacing $i$ alone by an independent coin changes the mean, in the order real minus independent, by exactly
$$
 p_i\mathbb E[\Delta_i f(A')-\Delta_i f(A)] .
$$
This remains true after freezing any previously replaced coins. Insert the elements of $A'\setminus A$ one by one. For each $j\in S$ the price is its mixed difference bound times
$$
 p_i\Pr(j\in A'\setminus A)
  =\Pr(i,j\in T)-p_i p_j .
$$
Monotonicity of planting is what permits the subtraction. Sum in any fixed order of replacement. Each unordered pair is paid once.

## The matching logarithm

Write $Z(A)=\sum_{M\subseteq A}w(M)$ for nonnegative weights, with $w(\varnothing)>0$. Assume that no two distinct interacting labels can appear in a positive-weight family. This holds for vertex-disjoint packings of independent sets, even with different sizes and a cutoff on family size.

Let $F=\log Z$. If the changes on adding $i$, $j$ and both are $a,b,c$, then
$$
 e^c=e^a+e^b-1,\qquad 0\le a+b-c\le ab.
$$
The first equality counts each feasible family by which of the two labels it uses. For the upper bound use
$e^{(1-a)b}\le e^{e^{-a}b}\le 1-e^{-a}+e^{-a}e^b$
by convexity. The lower bound follows by multiplying the two nonnegative increments of $Z/Z(A)$.

It follows that $\mathbb E F(T)\le\mathbb E F(J)$ without any increment bound. If $a\le D_i$, $b\le D_j$ and a scalar test $\psi$ has derivative bounded by $K$ and Lipschitz with constant $L$, then use
$$
 d_{ij}=(K+L)D_iD_j
$$
in the absolute form of (1) for $\psi\circ F$. Indeed replacing $c$ by $a+b$ in the test costs at most $Kab$. The remaining rectangular difference costs at most $Lab$ by applying the derivative bound to $x\mapsto\psi(x+a)-\psi(x)$.

For candidate vertex sets $B_i$ and $B_j$ the covariance is exactly
$$
 p_i p_j \left(2^{\binom{|B_i\cap B_j|}{2}}-1\right),
 \qquad p_i=2^{-\binom{|B_i|}{2}} .
$$
Thus the estimates of III §2 apply directly. The argument controls individual scalar readouts. It gives no total variation coupling of the entire family to independent labels.

## Formal results

The Lean statements use sums over a finite uniform space, so both sides include the same factor equal to its cardinality. [Palm](../../../lean/lean-4.34.1/Response/Zigzag/Palm.lean) states the two hypotheses and proves the covariance identity. [Path](../../../lean/lean-4.34.1/Response/Zigzag/Path.lean), [Replace](../../../lean/lean-4.34.1/Response/Zigzag/Replace.lean) and [Compare](../../../lean/lean-4.34.1/Response/Zigzag/Compare.lean) prove (1). [Labels](../../../lean/lean-4.34.1/Response/Zigzag/Labels.lean) supplies the actual graph model. [Pay](../../../lean/lean-4.34.1/Response/Zigzag/Pay.lean) proves the direction for $F$ and the quantitative bound for smooth tests.

# Two-book second moment for the terminal maximum codegree

**A conditional lower-bound criterion, not a theorem about the genuine maximum.** The proof below is purely combinatorial after specifying single- and two-book positive-query estimates. Its purpose is to record exactly which overlap estimates suffice at the proposed extreme scale, including repeated certificates from the same pair of endpoints.

Let $0<\varepsilon<2$ be fixed, put
$$
      k=\left\lfloor(2-\varepsilon)
                      \frac{\log n}{\log\log n}\right\rfloor,
      \qquad p\sim c/\sqrt n,\quad 0<c<\infty,
$$
and let $G$ be a random graph on $[n]$. A **book** $(A,S)$ consists of an unordered anchor pair $A$ and an unordered $k$-set $S$ disjoint from $A$. It is present if every edge from $A$ to $S$ is present; there is no requirement to list *all* common neighbors. For the triangle-free terminal graph $p$ would be $(2n)^{-1/2}$. Let $I_{A,S}$ be the presence indicator and $X=\sum I_{A,S}=\sum_{|A|=2}\binom{c_G(A)}k$.

Assume the following bounds, uniformly in the fixed indicated books:
1. **Single book:** $\mathbb P(I_{A,S}=1)\ge(1-o(1))p^{2k}$.
2. **Vertex-disjoint books:** $\mathbb P(I_{A,S}=I_{B,T}=1)\le(1+o(1))p^{4k}$.
3. **Books sharing vertices:** $\mathbb P(I_{A,S}=I_{B,T}=1)\le L_n p^{4k-e_\cap}$ where $e_\cap$ counts shared required edges, and $L_n=n^{o(1)}$. More generally any $L_n\le n^\delta$ with fixed $\delta<\min(\varepsilon,1)$ suffices.

Then $\mathbb P(\max_A c_G(A)\ge k)\to1$. Hypothesis 2 needs its relative $1+o(1)$; replacing it by the coarse bound $n^{o(1)}$ only for that dominant class does not give this conclusion by the argument. One may instead compare the disjoint two-book probability directly to $1+o(1)$ times the square of the true single-book probability, if that probability has a lower bound with enough slack for the overlap terms.

## 1. Count all roles, not just common leaves

Set
$$
  M=\binom n2\binom{n-2}k,\qquad \mu=M p^{2k}
     =\frac{n^2}{2}\frac{(np^2)^k}{k!}(1+o(1))
     =n^{\varepsilon+o(1)} .
$$
Thus $\mathbb EX\ge(1-o(1))\mu$. View an ordered pair of books as two independent uniform choices from the $M$ formal books when doing the deterministic count. For first $(A,S)$ and second $(B,T)$, put
$$
 t=|A\cap B|,\qquad u=|(A\setminus B)\cap T|,\qquad
 v=|(B\setminus A)\cap S|,\qquad \ell=|S\cap T|.
$$
The shared vertex count is $t+u+v+\ell$, and the shared required edge count is exactly
$$
                             e_\cap=t\ell+uv .                 \tag{1}
$$
An edge common to both books either has the same anchor/leaf orientation (both its anchor and its leaf are shared in those roles) or the two roles reverse (its endpoints are anchors of opposite books and leaves of the other book). These cases are disjoint and exhaust all required-edge intersections. In particular, even with disjoint anchor pairs, reverse-role edges may be shared. No triangle-freeness restriction is needed for this upper count; configurations impossible in a particular model simply have zero probability.

## 2. Distinct anchor pairs, including a shared endpoint

Fix $(A,S)$. When $t=0$ or $1$, the probability that a uniform second anchor pair has prescribed $t,v$ is at most $C n^{-t-v} k^v$: choose its $t$ members of $A$, $v$ members of $S$, and its other $2-t-v$ members outside both sets. Given that anchor pair, an upper bound for the exact class $(u,\ell)$ is
$$
 \binom{2-t}{u}\binom{k-v}{\ell}
             \frac{(k)_{u+\ell}}{(n-2)_{u+\ell}}
       \le C (Ck/n)^u(Ck^2/n)^\ell/\ell!.
$$
For the first inequality require some specified $u$ and $\ell$ distinct labels in a uniform $T$ and union over choices; ignoring additional exclusions only enlarges the probability. Here $(a)_j$ denotes the falling factorial; impossible classes may be set to zero.

Multiplying by $p^{-e_\cap}$ from (1) bounds the contribution of that class relative to two independent book weights by
$$
    C n^{-t} k^{u+v} n^{-u-v+uv/2}
             \frac{(C k^2 n^{-1+t/2})^\ell}{\ell!}.           \tag{2}
$$
The constants are independent of $k$; the fixed powers of $p$ in reverse roles and the $t\ell$ factors are included in $C$ and the geometric base. For $t=0$, any class with $u+v>0$ pays at least $1/n$ since $u,v\in\{0,1,2\}$ and $u+v-uv/2\ge1$. The remaining overlapping classes with $t=u=v=0,\ \ell\ge1$ have total $O(k^2/n)$. Thus all overlapping classes with $t=0$ sum to $O(k^4/n)$ in (2). For $t=1$ we have $u,v\le1$; the whole class sums to $O(1/n)$ because the $\ell$-factor sums to $1+O(k^2/\sqrt n)$ and the nonzero reverse-role terms are smaller. This handles both a shared anchor endpoint and overlapping common-neighbor sets without using any rare-event conditioning.

## 3. The same anchor pair and repeated books

Now $t=2,\ u=v=0$, so $e_\cap=2\ell$. The second anchor equals the first with probability $1/\binom n2$. Write $N=n-2$ and $\lambda=Np^2$, bounded above and below by positive constants. Conditional on equal anchors, $\ell$ is hypergeometric:
$$
       {\mathbb P}(|S\cap T|=\ell)
          =\frac{\binom{k}{\ell}\binom{N-k}{k-\ell}}{\binom Nk}.
$$
Uniformly for $0\le\ell\le k$, this probability times $p^{-2\ell}$ is at most
$$
  (1+O(k^2/N))\binom{k}{\ell}(k)_\ell\,\lambda^{-\ell}.
$$
Indeed compare $(N-k)_{k-\ell}$ and $(N)_k$ to their respective powers of $N$, using $k^2/N=o(1)$. Put $\ell=k-j$. The last expression is the identical-book contribution $k!\lambda^{-k}$ times $\binom{k}{j}\lambda^j/j!$, up to that uniform relative factor. Therefore the total same-anchor weight divided by $M^2p^{4k}$ in the second moment with overlap multiplier one is at most
$$
  \frac{1+O(k^2/N)}{\binom n2}k!\lambda^{-k}
    \sum_{j=0}^k\binom{k}{j}\frac{\lambda^j}{j!}
  \le \frac{1+o(1)}{\mu}\exp(2\sqrt{\lambda k}).               \tag{3}
$$
The summation bound follows from the diagonal terms of
$(\sum_{j\ge0}(\sqrt{\lambda k})^j/j!)^2$. This is subpolynomial overhead even though a high-codegree pair can create many certificates. In particular no separate bound on the maximum number of books at a single anchor is needed. The case $j=0$ includes the same exact book.

## 4. What remains probabilistic

The completely vertex-disjoint contribution to $\mathbb EX^2$ is at most $(1+o(1))\mu^2$ by assumption 2 and the trivial count $M^2$. By (2)–(3), the other contributions divided by $\mu^2$ are at most
$$
           L_n\left[O(k^4/n)+
                     \mu^{-1}\exp(O(\sqrt k))\right]=o(1).
$$
Thus Cauchy–Schwarz gives $\Pr(X>0)\ge(\mathbb EX)^2/\mathbb EX^2\to1$. Presence of a book is exactly the desired lower threshold for the maximum codegree. 

For the genuine terminal process all three positive-query hypotheses need a process-specific argument on growing templates. Fixed-template asymptotics or fixed-pair Poisson convergence do not give them. The disjoint two-book bound is relative at the same rare scale as the square of the single-book probability. In the overlapping classes only a coarse polynomial-error exponent smaller than $\min(1,\varepsilon)$ is necessary; the repeated-anchor estimate retains the exact Stirling slack $n^{-\varepsilon+o(1)}$. This note leaves those true survival estimates open.

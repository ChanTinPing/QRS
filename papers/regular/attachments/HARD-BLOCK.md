# A hard-colour bound for the normalizing mass

We sharpen [Warning II, §2](WARNING-LOW.md) for its use in (8). Write $r,\mu$ for probability tables on two copies of the alphabet $[k]\cup\{*\}$ with identical one-coordinate marginals. Put $\delta=r-\mu$. Set
$$
 A=\frac{q}{(1-p)^2},\quad
 J_{ij}=\frac{q\,{\bf1}_{i\sim j}}{(1-p{\bf1}_{i\ne *})(1-p{\bf1}_{j\ne *})},
 \quad K=J\otimes J
$$
where $q\ge0$, $p\ne1$, $kp^2\le1$. Suppose $K\mu=\mathbf1$. This is automatic for the reference table in Warning II since $K_{ab}\mu_b=P^0_a(b)$. The quantity in (8) satisfies
$$
 \boxed{\quad \sum_{a,b}r_aW_a(b)-1
 =r^\top K r-1 \le A^2\sum_{i,j\ne *}\delta_{ij}^2.\quad}
$$
Only the upper bound is needed there.

Indeed the linear terms vanish, leaving the quadratic form on $\delta$. For two zero-sum vectors $f,g$ substitute $f_*=-\sum_{i\ne *}f_i$ and similarly for $g$. Then
$$
 f^\top J g
 = A \left(p^2\sum_{i\ne *}f_i\sum_{j\ne *}g_j
       -\sum_{i\ne *} f_i g_i\right).
$$
In particular $-A\sum_{i\ne *} f_i^2\le f^\top J f\le0$ by Cauchy. Apply the identity in the second coordinate. Write $c_j=\delta_{\cdot j}$ and $s=\sum_{j\ne *}c_j$. All of these vectors sum to zero. Thus
$$
 \delta^\top K\delta=A\left(p^2s^\top Js-\sum_{j\ne *}c_j^\top Jc_j\right)
 \le A^2\sum_{i,j\ne *}\delta_{ij}^2.
$$
This proves the assertion without charging errors to soft coordinates.

For a direct entropy estimate set $\phi(x,y)=x\log(x/y)-x+y$ for $x\ge0,y>0$, with $0\log0=0$. If $L'\ge2$, $0<y\le T$, $\log(T/y)\ge L'$ and $x\le L'T$, then
$$
 (x-y)^2\le4T\phi(x,y).
$$
Indeed $\phi(x,y)\ge(\sqrt x-\sqrt y)^2$ by applying $\log t\le t-1$ at $t=\sqrt{y/x}$, with zero handled directly. This suffices for $x\le T$. Otherwise $\phi(x,y)\ge (L'-1)x$ and $(x-y)^2\le x^2\le L'Tx$. Take $L'=(\log m)/2$ and $T=\eta/(mL')$ on hard pairs, using $\mu_{ij}=\Theta(m^{-2})$ and $r_{ij}\le\eta/m$. For any fixed $\eta>0$ the hypotheses hold for all sufficiently large $m$. The resulting bound for (8) is
$$
 \frac d2\left(\sum_{a,b}r_a W_a(b)-1\right)
 \le \frac{4 A^2 d\eta}{m\log m} D_1.
$$
The coefficient is $O(\eta)$ uniformly in $\eta$ once $m$ is sufficiently large depending on $\eta$.

The [kernel reduction](../../../lean/lean-4.34.1/Response/Regular/Kernel.lean), [pointwise entropy estimate](../../../lean/lean-4.34.1/Response/Regular/Entropy.lean) and [combined finite inequality](../../../lean/lean-4.34.1/Response/Regular/Excess.lean) are proved in Lean. The last asymptotic substitution uses the scale estimates of Warning I.
# A two-coordinate avoidance bound

The large-set tail in [Warning II, §4.2](WARNING-LOW.md) can be estimated directly, without a square-root loss. The finite estimate below also applies to the regular letters of irregular hard rows in §5.

Let $\pi,\sigma$ be two projections of a single random letter onto the same alphabet. The projections can be dependent. Let $S,T$ be two subsets of an alphabet of size $k$. Suppose every letter of $S$ has probability at least $b$ in the first projection, and every letter of $T$ has probability at least $b$ in the second. Write
$$
 U(I,J)=\Pr(\pi\notin I,\ \sigma\notin J)
$$
for $I\subseteq S,\ J\subseteq T$. For $A\ge0,z\ge1$ and natural $n,D$, we have
$$
 \boxed{\quad z^n \sum_{\substack{I\subseteq S,\ J\subseteq T\\|I|+|J|\ge2n}}
 A^{|I|+|J|} U(I,J)^D
 \le 2\exp\!\left(kz(1+A)^2 e^{-Db}\right).\quad}
$$
See [pin_tail](../../../lean/lean-4.34.1/Response/Regular/PinTail.lean) and [the one-coordinate moments](../../../lean/lean-4.34.1/Response/Regular/Missing.lean).

Take $D$ independent draws and let $M,N$ be the missing sets inside $S,T$. Exchange the sum with the expectation. Each outcome contributes at most
$$
 z^n(1+A)^{|M|+|N|}{\bf1}_{|M|+|N|\ge2n}
 \le [z(1+A)^2]^{|M|} + [z(1+A)^2]^{|N|}.
$$
Indeed the larger missing count is at least $n$ when the indicator is nonzero. For $B=z(1+A)^2$,
$$
 \mathbb E B^{|M|}\le \mathbb E\sum_{I\subseteq M}B^{|I|}
 \le (1+B e^{-Db})^{|S|}
 \le \exp(kBe^{-Db}).
$$
The middle inequality uses $\Pr(I\subseteq M)\le (1-b|I|)^D\le e^{-Db|I|}$. The same proof applies to $N$.

In (22) take $D=d-2m-2$, $n=64$, $A=C(1+\log m)$ and $z=m^{19/20}$. The marginal lower bound is $b=(1-\varepsilon_0)/m$. With $\varepsilon_0<1/40$ the exponent is $O((1+\log m)^2 m^{-1/20+2\varepsilon_0})=o(1)$. The large-set sum is therefore $O(m^{-304/5})$, including the case $|I|+|J|=128$. This more than absorbs the polynomial prefactor in (22). The Lean theorem proves the finite inequality. The substitution uses the degree and alphabet scales of the paper.
# Comparing edge entropy without a cutoff on actual rows

The proof of [Warning II (3)](WARNING-LOW.md) can omit the small-row tail in the estimate of the edge entropy. Only the **planted** table needs a lower bound on its positive cells.

For $x,w\ge0$, $y>0$ put $c(x,y)=x\log(x/y)-x+y$ with the continuous convention at zero. If $L\ge1$ and $\log(x/y)\le L$ for $x>0$, then
$$
 c(x,y)\le260c(w,y)+260L(\sqrt x-\sqrt w)^2.
$$
The three cases in [RootTransfer](../../../lean/lean-4.34.1/Response/Regular/RootTransfer.lean) are as follows.

* If $x\le64y$, then $c(x,y)\le(x-y)^2/y\le130(\sqrt x-\sqrt y)^2$. Split the square at $\sqrt w$ and use $(\sqrt w-\sqrt y)^2\le c(w,y)$.
* If $64y<x\le4w$, then $\log(w/y)\ge2$. Thus $w\le c(w,y)$ and $w\log(w/y)\le2c(w,y)$. Use $c(x,y)\le x\log(x/y)\le4w(3+\log(w/y))$.
* Otherwise $x>64y$ and $x>4w$. Here $c(x,y)\le Lx\le4L(\sqrt x-\sqrt w)^2$.

For the port laws $r,\mu$ put $K_{ab}=J_{a_1b_1}J_{a_2b_2}$ as in (4). Then $0\le K_{ab}\le U=(q/(1-p)^2)^2$. The two tables
$$
 R_{ab}=K_{ab}\mu_a\mu_b,\qquad W_{ab}=K_{ab}r_ar_b
$$
are the planted edge law and the weighted reference table respectively. Assume $H$ is supported on the allowed pairs. On any positive cell of $H$, the lower bound $R_{ab}\ge\exp(-L)$ suffices because $H_{ab}\le1$. Forbidden pairs contribute zero. Apply the scalar bound and sum, using
$$
 \sum c(W_{ab},R_{ab})
 \le U\sum c(r_ar_b,\mu_a\mu_b)=2U D_1 .
$$
The last equality follows by expanding the product cost. In addition to the two weighted one-coordinate costs this expansion gives $(r_a-\mu_a)(r_b-\mu_b)$, whose sum is zero. We obtain
$$
 D(H\|R)\le520U D_1+260L E .
$$
See [EdgeEntropy](../../../lean/lean-4.34.1/Response/Regular/EdgeEntropy.lean) for the exact scalar identities, the cap and the sum. In the critical window the planted positive cells are bounded below by an absolute multiple of $m^{-4}$, so $L=O(\log m)$ and $U=O(1)$. This comparison allows arbitrary zero entries in $r$ and introduces no additive remainder. The later modification of the directional gauge on exceptional rows is a separate matter handled in [Exceptional rows](RARE.md).
# Directional loss on exceptional rows

In [Warning II, §3](WARNING-LOW.md) replace the asymptotic error terms arising from the exceptional rows in (7) and (8) by one explicit multiple of $D_1$. This does not require estimating the number of exceptional rows from the centre distribution.

## Weighted conventions

Use the notation $H,R=H^\circ,r,\mu$ of that section. In this note $W_{ab}=r_aW_a(b)$ and $P_{ab}=r_a P_a^0(b)$ include the row weights. Then
$$
 W_{ab}=W_{ba},\qquad P_{ab}P_{ba}=W_{ab}R_{ab}.
$$
Take $u\le\min\mu_a$, $0<4\tau\le u$ and declare any subset of rows with $r_a\le\tau$ exceptional. Suppose
$$
 \sum_bW_{ab}\le K r_a,\qquad r_a H_{ab}\le C W_{ab}.
$$
In the application (2) gives these bounds with $K=(q/(1-p)^2)^2$ and $C=1/q^2$. Indeed $H_{ab}\le r_b$ by symmetry, and on the allowed support $W_{ab}\ge q^2r_ar_b$.

Let $M$ be the weighted [directional test](DIRECTIONAL.md) with parameter $0\le t\le1/2$, replaced by $W$ on each exceptional row. Write $T_{ab}=M_{ab}/P_{ab}$ on the actual support. Let $Z_a>0$ satisfy $r_aZ_a=\sum_bM_{ab}$. Define
$$
 e(a)=\mathbf1_{\{a\ {\rm exceptional}\}}\log(1+C/r_a)
$$
for positive row mass and take $e(a)=0$ elsewhere. We have
$$
 H_{ab}/R_{ab}\le T_{ab}T_{ba}\exp(e(a)+e(b))
$$
on the actual support. In fact an unmodified entry lies below $H_{ab}+W_{ab}$ by the two-direction sum inequality. This is at most $(1+C/r_a)W_{ab}$ when $r_a>0$. Now use the unmodified product bound and the identity for $P_{ab}P_{ba}$.

## Paying for the replacement

If $N$ rows are exceptional, $N\le4D_1/u$. Each such row contributes at least $(\sqrt{r_a}-\sqrt{\mu_a})^2\ge u/4$ to the sum of nonnegative scalar costs $r_a\log(r_a/\mu_a)-r_a+\mu_a$. This covers zero rows too. Also,
$$
 \tfrac12\sum_{ab} H_{ab}(e(a)+e(b))
 \le N\tau(1+\log(1+C/\tau)).
$$
Indeed for $0<r\le\tau$ use $1+C/r\le(1+C/\tau)\tau/r$ and $\log(\tau/r)\le\tau/r-1$. The total increase in the mass of the test is at most $NK\tau$. Hence, writing $E=\sum_{ab}(\sqrt{H_{ab}}-\sqrt{W_{ab}})^2$,
$$
 \sum_a r_a\log Z_a + \tfrac12\sum_{ab} H_{ab}(e(a)+e(b))
 \le \frac{\sum_{ab}W_{ab}-1}{2}
 -\frac t6 E + \frac{4\tau}{u}(K+1+\log(1+C/\tau))D_1 .
$$
This follows from $\log Z\le Z-1$ and the two-direction mass gain. For $\tau=m^{-A}$, $u\asymp m^{-2}$ and bounded $C,K$, multiplication by $d=O(m\log m)$ gives error $O(m^{3-A}\log^2 m)D_1$. Thus $A>3$ suffices for this step, independently of any further requirements elsewhere in the proof.

The code [Rare](../../../lean/lean-4.34.1/Response/Regular/Rare.lean) proves the finite bounds. [FiniteDirectional](../../../lean/lean-4.34.1/Response/Regular/FiniteDirectional.lean) substitutes them into the Gibbs inequality, obtaining
$$
 \mathcal F\le -D_0+d\left[
 \frac{\sum W-1}{2}-\frac t6 E+
 \frac{4\tau}{u}(K+1+\log(1+C/\tau))D_1
 \right]+\sum_a r^0_a\log G_a.
$$
The statement leaves the conditional star normalizers $G_a$ explicit. The cap and support hypotheses, the star estimates and the final asymptotic comparison are still required for Warning II (1).
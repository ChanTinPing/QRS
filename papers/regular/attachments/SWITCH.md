# First derivative by deletion of a slot

This is the exact finite part of inequality (P) in [POINTWISE](POINTWISE.md). Write $d=n+1$ for the star degree, $k$ for the palette size, $p$ for a hard-letter probability and $*$ for a wildcard. All $Z_j=Z(p,j,n)$ and $Y_j=Y(p,j,n)$ refer to the tail of length $n$. We use $Z_k,Y_k>0$, $(1-kp)Z_k=Y_k$ and $q=1-kp^2>0$.

## A uniform rate with no asymptotic error

In the iid tail the probability of missing precisely the two distinct prescribed colours $i,j$ is
$$
 \Delta = 2Z_{k-1}-Z_k-Z_{k-2}.
$$
Indeed, the probability of missing precisely $i$ among the colours other than $j$ is $Z_{k-1}-Z_{k-2}$. Subtract the probability $Z_k-Z_{k-1}$ of missing precisely $i$ in the full palette. The unordered pair events are disjoint and contained in the event of at least two missing colours. Thus for $k\ge2$
$$
 0\le\beta:=\Delta/Y_k\le\frac{2}{k(k-1)}.
$$
See [TwoMissing](../../../lean/lean-4.34.1/Response/Regular/TwoMissing.lean) and [SwitchRate](../../../lean/lean-4.34.1/Response/Regular/SwitchRate.lean). This argument also works for any iid letter law constant on a marked subset.

Write $a$ for the centre, $u$ for the output after deleting a slot, $b$ for its input. On the valid star, $a=i,u=*,b=j$ with distinct hard $i,j$ holds exactly when $b=j$ and the tail misses precisely $i,j$. This gives joint probability $p\Delta/(qZ_k)$. The directed port $(*,j)$ has probability $(1-kp)p/q$. The ratio when defined is $\beta$. Every hard output retains its centre and a wildcard input cannot cause a change. Put
$$
 L_i(j)=\mathbf1_{j\ne i},\qquad L_*(j)=1-k,\qquad L_a(*)=0
$$
for hard $i,j$. The joint law is the port law multiplied by
$$
 R(a;u,b)=\mathbf1_{a=u}+\beta\mathbf1_{u=*}L_a(b).
$$
[JointFactor](../../../lean/lean-4.34.1/Response/Regular/JointFactor.lean) proves the identity as a product, so it remains true for zero-probability ports.

## Paired derivative

In the paired model let $a,u,b$ now denote pairs, $J$ the compatibility kernel, $\mu$ the independent port marginal and $\mu^0$ the independent centre law. For any test $T$ define
$$
 v_u(b)=J_{ub}\mu_b(T_{ub}-1).
$$
[PairedJoint](../../../lean/lean-4.34.1/Response/Regular/PairedJoint.lean) factors the law at each slot. Differentiating at zero the conditional expectation of the product of $1+x(T_{ub}-1)$ gives
$$
 F_a=\frac d{\mu^0_a}\sum_u \mu_u\sum_b v_u(b)R(a_1;u_1,b_1)R(a_2;u_2,b_2).
$$
For normalized rows $\sum_b v_u(b)=0$. Set $c=(*,a_2)$, $e=(a_1,*)$, $f=(*,*)$. The expression simplifies to
$$
 F_a=\frac d{\mu^0_a}\left[
 \beta\mu_c\sum_b v_c(b)L_{a_1}(b_1)
 +\beta\mu_e\sum_b v_e(b)L_{a_2}(b_2)
 +\beta^2\mu_f\sum_b v_f(b)L_{a_1}(b_1)L_{a_2}(b_2)\right].
$$
[TransferDeriv](../../../lean/lean-4.34.1/Response/Regular/TransferDeriv.lean) and [SplitTransfer](../../../lean/lean-4.34.1/Response/Regular/SplitTransfer.lean) verify these formulas. Repeated wildcard coordinates require no new cases. The [proof of (P)](FIRST-ORDER.md) bounds these signed row sums and mass ratios. The second-order estimate (Q) is separate.

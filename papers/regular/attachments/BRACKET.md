# A power test for the warning fixed point

Write $Z(p,r,j)$ and $Y(p,r,j)$ for the probabilities of missing at least one and at least two of $r$ designated colours in $j$ draws, each designated colour having probability $p$. We use [the recurrence definitions](../../../lean/lean-4.34.1/Response/Regular/Occupancy.lean). Set
$$
 T_i(p,r,j)={r\choose i}(1-ip)^j,\qquad 1\le i\le3.
$$
For $p\ge0$, $rp\le1$, [Bonferroni](../../../lean/lean-4.34.1/Response/Regular/Bonferroni.lean) proves
$$
 T_1-T_2\le Z\le T_1,\qquad T_2-2T_3\le Y\le T_2.
$$
The proof is a single positive recursion comparison. Each of $Z,Y$ and every linear combination of the three $T_i$ satisfies
$$
 F(r+1,j+1)=(1-(r+1)p)F(r+1,j)+(r+1)pF(r,j).
$$
For $Y$ this follows algebraically from the recurrence defining the probability that all designated colours have been seen. It suffices to check the inequalities for zero colours and for zero draws. In the latter case the inequalities reduce to polynomials in the integer $r$.

Put $r=k$, $j=d-1$. Here $p$ is the hard-colour probability, so the corresponding wildcard probability is $1-rp$. Let $0<l\le h$, $rh\le1$. Suppose
$$
 T_2(l)\le(1-rl)(T_1(l)-T_2(l)),\qquad
 (1-rh)T_1(h)\le T_2(h)-2T_3(h).
$$
Then the continuous function $(1-rp)Z(p)-Y(p)$ is nonnegative at $l$ and nonpositive at $h$. [Bracket](../../../lean/lean-4.34.1/Response/Regular/Bracket.lean) gives a root in $[l,h]$. The root has positive hard mass, as required by the strict-sign argument. Application to the fractional fixed point also needs $Z>0$, which follows whenever $T_1>T_2$. The endpoint verification in the asymptotic window and uniqueness are separate issues.
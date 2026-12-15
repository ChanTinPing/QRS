# Uniqueness by finite differences

The [bracket test](BRACKET.md) gives existence. For $r\ge2$, add the single test
$$
 (r-1)j(1-2l)^{j-1}<T_1(h)-T_2(h).
$$
Here and below the factor $j(1-2l)^{j-1}$ means zero for $j=0$. There is then exactly one root $p$ in the bracket and $Z(p,r,j)>0$ throughout.

For $F=Z,Y$ write $D_F(r,j)=F(p,r+1,j)-F(p,r,j)$. Subtracting the recursions gives
$$
 D_F(r+1,j+1)=(1-(r+2)p)D_F(r+1,j)+(r+1)p D_F(r,j).
$$
Thus $D_Z(r,j)\ge0$ and $D_Y(r,j)\le r(1-2p)^j$ for $(r+1)p\le1$. These follow by induction, starting at $j=0$ and $r=0$. The first bound also gives $Z(p,r,j)\ge Z(q,r,j)$ when $p\le q$ and $rq\le1$.

For $l\le p<q\le h$, the second bound gives
$$
 Y(p,r,j)-Y(q,r,j)\le (q-p)r(r-1)j(1-2p)^{j-1}.
$$
To see the induction step, first change the coefficients in the one-step recursion from $q$ to $p$, holding the input values at $q$. The cost is $(q-p)r D_Y(r-1,j)$ at parameter $q$. The difference remaining in the input values is controlled by induction using the positive coefficients for $p$. Their action on $r(r-1)$ multiplies it by $1-2p$. Combining the two terms gives the stated bound at $j+1$.

The decrease in $(1-rp)Z$ is at least $r(q-p)Z(h,r,j)$, strictly more than the possible decrease in $Y$. This proves strict decrease of the fixed-point residual. See [Gaps](../../../lean/lean-4.34.1/Response/Regular/Gaps.lean) and [Speed](../../../lean/lean-4.34.1/Response/Regular/Speed.lean). The argument controls the whole interval, including the sign of the denominator, without choosing a particular solution.
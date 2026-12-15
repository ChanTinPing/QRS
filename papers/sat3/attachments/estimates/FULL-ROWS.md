# 3-SAT North IV. The full-end quadratic response is below .9036

Internal proof and [exact standard-library certificate](verify_rows.py). Take the scalar fixed point and moment hypotheses of [South XVI §4](../planting/TRANSVERSE.md); we need only the first 18 of the moment boxes and $\lambda=3\alpha_*/2\in[6.40017,6.40018]$. The identification of that scalar input is inherited. This is a bound for the full-revelation end, not a bound for both endpoints or for all interior channels.

## 1. Rows

Let $c_i=EX^i$ and let $A,D$ be independent copies of the survival product $\prod_{j\le\mathrm{Pois}(\lambda)}(1-X_j X'_j)$, with iid inputs of law $X$. Define $L$ on zero-indexed sequences and the full-end Gram matrix $K$ by
$$
 (Lf)_i=E[A f_{\mathrm{Bin}(i,A)}],\qquad K=L^*L.
$$
The row sums of $L$ are $EA$; the columns sum to one since $A>0$ a.s. The following certificate holds for **every** row:
$$
 \frac{2\lambda c_{i+1}(Kv)_i}{v_i}
   < .9036\min(1,c_{i+1}/c_{13}),                                     \tag{1}
$$
where $v$ is the following vector divided by $10^6$, and constant from index 12:
$$
 1000000,310616,136607,72336,43049,27771,19011,13629,10146,
 7790,6135,4935,4042 .
$$
Thus $2\lambda\|\sqrt c K\sqrt c\|\le .9036$ with $c$ indexed from $c_1$. More precisely $2\lambda\|Lf\|_2^2\le .9036\sum_i f_i^2/\max(c_{i+1},c_{13})$, by the nonnegative entries, symmetry and weighted AM–GM. One first applies this to finitely supported inputs. Because $v$ is decreasing, $Lv$ is decreasing, and $L^*$ averages at the time of the $(i+1)$st success minus one for a fresh $A$. Hence $Kv$ is decreasing and only rows $0,\ldots,12$ need verification.

Put $W=A+D-AD$ and
$$
 U=(1-A)D/W,\quad V=(1-D)A/W,\quad C=AD/W.
$$
Then $U,V$ each have the given scalar law and $U+V+C=1$. Summing the binomial row generating functions gives
$$
 \sum_{i,j\ge0}K_{ij} z^i p^j
 =E\frac{AD}{1-(1-A+Az)(1-D+Dp)}
 =E\frac{C}{1-Vz-Up-Czp}.                                             \tag{2}
$$
Let $P_{00}=1$, negative indices zero, and use $P_{ij}=VP_{i-1,j}+UP_{i,j-1}+CP_{i-1,j-1}$ otherwise. Thus
$$
 (Kv)_i=v_{12} EA+ E T_i,\qquad
 T_i=\frac C2\sum_{j<12}(v_j-v_{12})(P_{ij}+P_{ji}).                  \tag{3}
$$

## 2. A dual certificate on the whole square

For each $i$ the checker takes a signed linear combination $B_i$ of the functions
$$
 1,\quad (U^j+V^j)/2\ (1\le j\le18),\quad
 (A^kD^j+A^jD^k)/2\ (1\le j\le5,\ 0\le k\le j),                      \tag{4}
$$
in the indicated order, the last group ordered by $j$ then $k$. Their expectations are bounded respectively by one, the scalar moment boxes and products of independent moments
$$
 EA^j=\exp\left(\lambda\sum_{r=1}^j(-1)^r\binom jr c_r^2\right).
$$
Use both signs when taking bounds, and Taylor degrees 33 and 34 at the lower and upper nonpositive exponents. Each row of the embedded array B has denominator $10^{12}$; the script spends the remaining room below a target of .90359 on the constant coefficient, rounding down. Its two checks are the cost bound in (1) using this adjusted $B_i$ and the pointwise inequality $B_i\ge T_i$. Linear programming was used to find the coefficients, not to verify them.

For the pointwise check sort $U\ge V$ by symmetry. Define parameters $x=V/(1-U)$, $s=(1+x)(1-U)=1-U+V$ in $[0,1]$, and write
$$
 M=1+x,\quad N=1+x-sx,\qquad
 u=1+x-s,\quad h=sx,\quad e=s(1-x).
$$
Then $(U,V,C)=(u,h,e)/M$, $A=e/N$, $D=1-x$. Multiply $B_i-T_i$ by $2\cdot10^{12}M^{24}N^5$. This gives a polynomial with integer coefficients: $Q_{ij}=M^{i+j}P_{ij}$ satisfies the recurrence with multipliers $(h,u,eM)$, and $i+j+1\le24$ in (3). The constant term in (4) has cleared numerator $2M^{24}N^5$ before multiplying by the integer coefficient, the scalar terms $(u^j+h^j)M^{24-j}N^5$, and the product terms $(e^k D^jN^{5-k}+e^jD^kN^{5-j}) M^{24}$. The cleared target terms are $(v_j-v_{12})10^{12}e(Q_{ij}+Q_{ji})M^{23-i-j}N^5$.

Finally use bivariate Bernstein coefficients on the entire square. In degree $n$, $t^j$ has coefficients $\binom ij/\binom nj$ at indices $i\ge j$ and zero before. Clear the denominators by a common positive multiple per axis. When some coefficients are negative, bisect, alternating the two axes. De Casteljau averages rounded **down** preserve lower bounds on all subsequent coefficients. Nonnegative coefficients suffice by nonnegativity of the basis. The reported leaf counts for rows 0–12 are
$$
                 1,2,4,4,10,16,23,42,38,37,37,41,57
$$
with maximum binary depth 12. Use Python 3.9+ with assertions enabled.

## 3. What this buys for the sign problem

In [Abstraction II (4)](../sign/STATIONARY-GAP.md) take $m=EP^s X^t$, $c=c_{t+1}$, $d=c-m$, $s\ge2,t\ge0$. At a stationary channel,
$$
 \frac{\Phi-F_0}{\lambda}
 \le\sum_{s,t}\frac{c d^2}{s(s-1)}
 \left[a q_{t+1}(2-d/c)^2+2 b(2-d/c)-2+\frac43 d/c\right],
 \quad q_n=.9036\min(1,c_n/c_{13}).                                  \tag{5}
$$
We may use that note's original $(a,b)$ or take $(.221562,.289427)$ by making the tangent at $k=.84$ rather than $.4$. Indeed for $F=(e^k-1)/k$, $G=(F-1)/k$, the degree-22 exponential polynomial and twice the next term enclose $G'/F'$ between .289426 and .289427 and $G-G'F/F'$ between .221561 and .221562. The tangent proof applies unchanged. For this latter choice the bracket is strictly negative at $q=.9036$ and $d/c=0,.585$ and thus throughout the intervening interval by convexity. In particular, any different stationary rival scoring at least $F_0$ must have $\sup_{s,t}d/c>.585$.

This last condition is only a consequence illustrating the constants. In the remaining purely soft case the supremum is one. Using (5) there requires control of how much quadratic mass can occur high in $s$, not a pointwise bound on its last rows.
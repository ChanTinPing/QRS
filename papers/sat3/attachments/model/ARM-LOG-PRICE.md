# When does a stationary SAT prior pay for its own tail?

The scalar recursion is a product of independently sampled two-input
responses. The *two inputs* matter: a large odds ratio at their
product requires two large input odds ratios. This lets a short finite
list of ordinary moments control an unbounded observable.

**Fixed-point test.** At any rate $0\le d\le6.401$, a stationary law
satisfying just the first 49 upper rows (through order 149) in the
[ordinary moment box](../../../../lean/lean-4.34.1/Response/SATSign/OrbitData.lean)
automatically has $X<1$ almost surely and
$$
                     E(1-X)^{-1}\le5. \tag{1}
$$
In fact the same argument gives $E(1-X)^{-1}<4.54$ with the constants below.
No prior inverse moment, quantitative or qualitative, is an input.

This is an alternative check at a **fixed point**. It does not prove
existence, identify an orbit, or replace the bound needed during a
nonstationary self-map argument in [REAL-GRID](REAL-GRID.md).
This note is a mathematical proof with a rational arithmetic check;
it is not a Lean receipt or a priority claim for qualitative integrability.

## 1. The scalar response

Take independent arms $A,D$ distributed as
$\prod_{i=1}^N(1-Z_i)$ where $N$ is Poisson of mean $d$ and
$Z_i=X_iX'_i$ with all inputs independent of one another and the count,
each of law $X\in[0,1]$. Stationarity means
$$
                     X\ \stackrel{\mathrm{law}}=\ 
                     \frac{(1-A)D}{A+D-AD}.                  \tag{2}
$$
At a zero denominator any value in $[0,1]$ is allowed in this test.
If $d=0$, $X=0$ almost surely. Otherwise $p=\Pr(X=1)$ satisfies
$p\le\Pr(A=0)=1-\exp(-d p^2)\le d p^2$.
Since $p\le EX^{149}<.002$, this forces $p=0$.

Set $Y=X/(1-X)$, $R=Z/(1-Z)$, $x_j=EX^j$. Formula (2) gives
$$
             Y\ \stackrel{\mathrm{law}}=\ D\left(\prod_{i=1}^N(1+R_i)-1\right),
             \qquad R\le\min(Y_1,Y_2),                       \tag{3}
$$
where the two input odds on the right are independent. We never
assume that $EY$ is finite.

## 2. A first crossing would contradict stationarity

Write $v(T)=E\min(Y,T)$ and $b(T)=E\min(R,T)$. The elementary
identity, with $y=z/(1-z)$, gives for every integer $k\ge2$
$$
       \min(y,T)\ \le\ \sum_{j=1}^{k-1}z^j+z^k(1+\min(y,T)).
                                                                  \tag{4}
$$
There is equality for $y\le T$; otherwise the slack is
$(1-z^k)(y-T)$. Apply (4) to $Z$ and use $R\le Y_1$ in its remainder.
Factor out $E(X'_1)^k=x_k$ by independence and bound $X_1^k\le1$:
$$
              b(T)\le\sum_{j=1}^{k-1}x_j^2+x_k(1+v(T)).        \tag{5}
$$

Truncate **the individual insertions** $R_i$ at $T$ in (3). If all
$R_i\le T$, the truncated product is the original product. Otherwise
charge at most $T$ for the missed part of $\min(Y,T)$. The union
bound given $N$, independence of $D$ and the Poisson generating
function give
$$
 \begin{aligned}
 v(T)&\le E D\,(\exp(d b(T))-1)+T d\Pr(R>T)\\
     &\le \exp\{d(b(T)-x_1^2)\}-\exp(-d x_1^2)
                     +d\,v(T)^2/T .                            \tag{6}
 \end{aligned}
$$
Here $ED=\exp(-d x_1^2)$ **cancels the first term of (5) in the
exponent**, and $\Pr(R>T)\le\Pr(Y>T)^2\le(v(T)/T)^2$.

Take $k=149$. Monotonicity of the moments and the tabulated upper
endpoints imply
$$
 x_1<.43,\qquad \sum_{j=1}^{148} x_j<2.8,\qquad
 \sum_{j=2}^{148} x_j^2<.20,\qquad x_{149}<.002 .               \tag{7}
$$
By (4) on $X$, $v(500)<2.8+.002\cdot501=3.802<4$. The function
$v$ is continuous (even 1-Lipschitz). If it ever reached 4, at
the first such $T\ge500$ equations (5)–(7) would give
$$
 4\le\exp(6.401\cdot.21)-\exp(-6.401\cdot.43^2)
                   +16\cdot6.401/500<3.75.
$$
Consequently $v(T)<4$ for every $T$. Monotone convergence proves
(1). Substituting $v(T)<4$ back into (5)–(6) for $T\ge500$ and
letting $T$ increase gives $EY\le\exp(6.401\cdot.21)-\exp(-6.401\cdot.43^2)<3.84-.30=3.54$.

## 3. Qualitative regularity needs no moment box

For any finite $d$, if (2) holds with $X<1$ almost surely,
then $E(1-X)^{-s}<\infty$ for every $s>0$. Here is a short proof
independent of (7). Write $L=-\log(1-X)$.
Since $1-X=A/(A+D-AD)\ge A$ in the update, $L$ is bounded in
the coupling by a Poisson sum of independent copies of
$\min(L_1,L_2)$, where $L_1,L_2$ are independent copies of $L$.
For $H(T)=E\exp(a\min(L,T))$, truncate each summand separately,
using $\min(\sum z_i,T)\le\sum\min(z_i,T)$ for nonnegative $z_i$.
Splitting the two-input expectation at $L_1>C$ gives
$$
           H(T)\le\exp\{d(\exp(aC)-1+\Pr(L>C)H(T))\}.            \tag{8}
$$
Choose $C$ large, then $a>0$ small, so the right side at
$H(T)=2$ is strictly below 2. Continuity in $T$ on bounded intervals
and $H(0)=1$ forbid a first crossing. Thus $E e^{aL}\le2$.
Since $2\min(L_1,L_2)\le L_1+L_2$,
$E e^{2aL}\le \exp\{d((E e^{aL})^2-1)\}$. Iterate.

The quantitative argument in §2 and this qualitative one use the
same principle: test a **bounded** price first and rule out its first
crossing, rather than presupposing a small solution of the untruncated
moment inequality.

## Exact check of (7) and the two exponential comparisons

Run from the repository root. The last fraction in each exponential
bound sums a geometric majorant of all omitted Taylor terms.

```python
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import re

rows = Path("lean/lean-4.34.1/Response/SATSign/OrbitData.lean").read_text()
rows = rows.split("def orbitRows",1)[1].split("def alphaNumerators",1)[0]
U = {int(i): Q(int(b), 10**10)
     for i,b in re.findall(r"\((\d+), \d+, (\d+)\)",rows)}
def upper(j):
    return U[max(i for i in U if i <= j)]
def exp_up(x):
    assert 0 <= x < 14
    return (sum(x**i / factorial(i) for i in range(13))
            + x**13/factorial(13)/(1-x/14))
d = Q(6401,1000)
s = sum(upper(j) for j in range(1,149))
v = sum(upper(j)**2 for j in range(2,149))
assert upper(1) < Q(43,100) and upper(149) < Q(2,1000)
assert s < Q(28,10) and v < Q(1,5)
assert exp_up(d*Q(21,100)) < Q(384,100)
assert exp_up(d*Q(43,100)**2) < Q(10,3)
assert Q(384,100)-Q(3,10)+16*d/500 < Q(15,4)
print(s,v,upper(149))
```

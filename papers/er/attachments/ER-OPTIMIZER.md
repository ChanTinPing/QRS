# ER I. Eliminating the distributional optimization in the ACG bound

Ordinary Erdős–Rényi, not the regular graph. This note evaluates the *published upper criterion*, without asserting its positive side is sufficient for colourability. For all sufficiently large fixed $k$ the threshold of that criterion is a computable single root on a contractive branch. A variational descent identity works at every $k\ge3$. No finite-support restriction, replica-symmetry assumption, or population-dynamics experiment is needed.

References: [Ayre, Coja-Oghlan and Greenhill (ACG), equations (1.9)–(1.10) and Theorem 1.3](https://arxiv.org/pdf/1812.09691); for the earlier physical predictions see the [2004 analysis of Krzakala, Pagnani and Weigt](https://arxiv.org/abs/cond-mat/0403725). Here $d$ is the **real average degree** of $G(n,d/n)$; the limit $n\to\infty$ precedes any $k$-asymptotics.

## 1. Statement

Write $m=k-1$, $L=\log m$, and let $P$ be a probability law on $[0,1]$. For a finite list $\mathbf u=(u_1,\ldots,u_j)$, sample independent letters $Y_i$ with wildcard probability $u_i$ and probability $(1-u_i)/k$ of each hard colour. Write $M$ for the number of missing hard colours and put
$$
 Z(\mathbf u)=\Pr(M\ge1),\qquad
 Y(\mathbf u)=\Pr(M\ge2),\qquad
 \beta(\mathbf u)=Y(\mathbf u)/Z(\mathbf u),\qquad
 q(u,v)=1-\frac{(1-u)(1-v)}k. \tag{1}
$$
The empty list has $Z=Y=1$. All denominators are positive since $Z\ge(1-1/k)^j$. Use independent $D\sim{\rm Po}(d)$ and $U_1,U_2,\ldots\sim P$, and define
$$
 T_dP=\mathcal L(\beta(U_1,\ldots,U_D)),\qquad
 \Phi_d(P)=\mathbb E\log Z(U_1,\ldots,U_D)
                -\frac d2\mathbb E\log q(U_1,U_2).
 \tag{2}
$$
By inclusion-exclusion the latter is exactly ACG (1.9). The allowed measures in ACG §1.3 are all probability distributions on $[0,1]$, so every segment in (7) below is admissible. Set $\phi(d)=\min_P\Phi_d(P)$, $d_k^*=\inf\{d>0:\phi(d)<0\}$.

**Theorem.** For every $k\ge3$ and $d>0$, every minimizing law is a fixed point of $T_d$. For all sufficiently large $k$, throughout
$$
 d=(2k-1)\log k-c,\qquad 0\le c\le2,
 \tag{3}
$$
$T_d$ maps the laws with mean at most $1/m$ into themselves and is strictly contractive there in $W_1$, with constant $O(L/m)$. Denote its unique fixed point on that set by $P_d$. Then
$$
 \begin{aligned}
 \phi(d)&=\min(0,S(d)),& S(d)&=\Phi_d(P_d),\\
 S'(d)&=\tfrac12\mathbb E_{P_d\otimes P_d}\log q(U,V)<0,&
 S(d)&=\frac{c-1}{2m}+O(L/m^2).
 \end{aligned} \tag{4}
$$
In particular $d_k^*$ is exactly the unique zero of $S$ in (3), not just bounded above by it. For $d>d_k^*$ the published ACG theorem excludes $k$ colours whp. The opposite implication for $d<d_k^*$ is a separate problem.

## 2. Variational descent

The [exact finite difference argument](FIRST-VARIATION.md) gives a Lean-checked alternative for the fixed-point conclusion of this section. It requires only the first moment of the Poisson degree.

The key identity is
$$
 Z(\mathbf u,v)=Z(\mathbf u)\,q(\beta(\mathbf u),v).
 \tag{5}
$$
Indeed a valid list becomes invalid precisely if it is missing a unique colour and the new letter supplies it. This also shows the effect on the logarithm of adding any single letter is uniformly bounded.

Put $K=-\log q$. On signed measures of mass zero,
$$
 \|\Delta\|_K^2=\iint K(u,v)\,d\Delta(u)\,d\Delta(v)
 =\sum_{\ell\ge1}\frac1{\ell k^\ell}
          \left(\int(1-u)^\ell\,d\Delta(u)\right)^2.
 \tag{6}
$$
This is strictly positive unless $\Delta=0$, by polynomial approximation. The minimum defining $\phi$ exists by weak continuity on a compact set: the integrands are continuous at each finite degree and $|\log Z|\le D|\log(1-1/k)|$ gives uniform integrability. For any two laws $P,Q$, differentiation of the product measures in the Poisson sum and removal of one distinguished entry give
$$
 \frac{d}{dt}\Phi_d(P+t(Q-P))\bigg|_{t=0}
 =-d\iint K(u,v)\,d(T_dP-P)(u)\,d(Q-P)(v).
 \tag{7}
$$
In the vertex term the remaining list is again Poisson by size bias, and the constant $\log Z(\mathbf u)$ in (5) integrates to zero. The derivative is justified e.g. by the Poisson second moment. In particular **$Q=T_dP$ gives descent $-d\|T_dP-P\|_K^2$**. This proves the first assertion.

The function $\phi$ is nonincreasing on $[0,\infty)$. At fixed $P$ the Poisson derivative and (5) give
$$
 \partial_d\Phi_d(P)
   =\iint\log q\,d(T_dP)\,dP-\tfrac12\iint\log q\,dP\,dP .
 \tag{8}
$$
These derivatives are uniformly bounded, so $\phi$ is Lipschitz. At any positive differentiability point its derivative is bounded above by (8) at a minimizer, which is nonpositive by the fixed-point conclusion. Integrate. This step rules out an earlier negative interval outside (3).

## 3. Classification of relevant fixed points

For a list as in (1) put $p_i=(1-u_i)/k$, $V_h=\binom kh\prod_i(1-hp_i)$ and
$$
 A=\prod_i\frac{1-2p_i}{1-p_i},\qquad V_2/V_1=m A/2.
$$
These $V_h$ are the binomial moments of $M$. Bonferroni gives $V_1-V_2\le Z\le V_1-V_2+V_3$, $V_2-2V_3\le Y\le V_2$; the latter follows by checking each missing count. Also $V_3/V_1\le C(m A)^2$ by $1-2x\le(1-x)^2$ with $x=p_i/(1-p_i)$. We get, uniformly in every finite list,
$$
 0\le\beta\le m A,\qquad
 |\beta-m A/2|\le C(m A)^2,\qquad
 \left|\log(Z/V_1)+m A/2\right|\le C(m A)^2.
 \tag{9}
$$
For $m A\le1$ use the displayed Bonferroni bounds. For $m A>1$ also use $Z\ge V_1/(1+m A)$ from the second moment of $M$.

Let $t=\mathbb E_P(1-U)$ and $X=(1-U)/(k-1+U)$. Then
$$
 \mathbb E A=e^{-d\mathbb E X}\le e^{-dt/k},
 \qquad
 \mathbb E A^2=\exp[-2d\mathbb E X+d\mathbb E X^2].
 \tag{10}
$$
If a fixed point has $t\ge3/4$, (9) first gives $1-t=O(m^{-1/2})$, then $1-t=O(1/m)$. In the latter range $\mathbb E X=1/m+O(m^{-2})$, so (9)–(10) give
$$
 \mathbb E_{T_dP} U=\frac{1+O(L/m)}{2m}.
 \tag{11}
$$
This also proves that the indicated mean ball is invariant.

If $t\le1/4$, the only fixed point is $\delta_1$. In fact, unconditionally the numbers of occurrences of each colour are independent Poisson variables of mean $dt/k$. Conditional on the list let $P_1=\Pr(M=1\mid\mathbf U)$. At a fixed point, Cauchy gives
$$
 t=\mathbb E(P_1/Z)
 \le [k(1-e^{-dt/k})^{k-1}]^{1/2}\,
          [\mathbb E Z^{-2}]^{1/2}.
 \tag{12}
$$
The last expectation is at most $\exp\{d[(1-1/k)^{-2}-1]\}=m^{O(1)}$. First (12) gives $t\le\exp(-\Omega(\sqrt m))$, since $e^{-dt/k}\ge c_0/\sqrt m$. Now use $1-e^{-dt/k}\le dt/k$ in (12); if $t>0$, dividing by $t$ gives $1\le m^{O(1)}(d/k)^{m/2} t^{m/2-1}=o(1)$.

In the middle $1/4\le t\le3/4$ we have $\Phi_d(P)>0$ even without a fixed-point assumption. Indeed $2V_2\le V_1^2$, so $Z\ge V_1/(1+V_1)$. The compound Poisson variable $\log V_1$ has mean $(1-2t)L+O(L/m)$ and variance $O(L/m)$, uniformly. Therefore
$$
 \Phi_d(P)\ge L\left(\min(0,1-2t)+t^2\right)-O(1)
             \ge L/16-O(1).
 \tag{13}
$$
Here $\log Z\ge\min(0,\log V_1)-\log 2$, and $-\log q\ge(1-u)(1-v)/k$. As $\Phi_d(\delta_1)=0$, this proves the required exclusion.

### An alternative bound with no variance estimate

There is also a direct argument for (13) which works for arbitrary input laws. Put $t=1-\mathbb E U$ and $b=\mathbb E V_1=k\exp(-dt/k)$. The factorial moment bound above gives $Z\ge V_1/(1+V_1)$. Apply the tangent inequality
$$
\log(1+V_1)\le\log(1+b)+(V_1-b)/(1+b)
$$
before averaging. The linear term vanishes exactly. Also $\log(1-(1-u)/k)\ge -(1-u)/(k-1)$, so $\mathbb E\log V_1\ge\log k-dt/(k-1)$. Keeping the first term in the kernel expansion gives
$$
\Phi_d(P)\ge\log k-\frac{dt}{k-1}
   -\log(1+k\exp(-dt/k))+\frac{dt^2}{2k}.
$$
Write $L'=\log k$ and $z=L'-dt/k$. For $L'\ge64$ in (3), the difference between $dt/(k-1)$ and $dt/k$ is at most one. If $z\ge0$, the right side is at least $(L'-1)t^2-2$. If $z<0$, it is at least $L'(1-t)^2-2$. Both bounds are strictly positive on the stated middle interval. [The finite missing-count bound](../../../lean/lean-4.34.1/Response/ER/Second.lean), [tangent estimate](../../../lean/lean-4.34.1/Response/ER/Jensen.lean), [Poisson average](../../../lean/lean-4.34.1/Response/ER/Lower.lean) and [strict exclusion](../../../lean/lean-4.34.1/Response/ER/Middle.lean) have separate formal proofs. The large sufficient cutoff keeps the arithmetic short. It is only used in this estimate.

## 4. Contraction, the derivative and the crossing

An [explicit alternate proof](SMALL-BRANCH.md) constructs the fixed point by minimization over an invariant mean ball and proves uniqueness by testing Lipschitz functions. The rest of this section gives the sharper asymptotic estimates used for the crossing.

For a distinguished input $u$ with remaining list $\mathbf w$, differentiation gives $\partial_u Z=\Pr_{\mathbf w}(M=1)/k$ and $\partial_u Y=2\Pr_{\mathbf w}(M=2)/k$. Since $Z(\mathbf w,u)\ge(1-1/k)Z(\mathbf w)$ and $\beta(\mathbf w,u)\le \beta(\mathbf w)/(1-1/k)$, it follows that
$$
 |\partial_u\beta(\mathbf w,u)|\le\frac{6}{k}\beta(\mathbf w)
                       \le\frac{6m}{k} A(\mathbf w). \tag{14}
$$
For two laws in the mean ball couple the inputs optimally and use the same Poisson list length. Replace inputs one at a time. At any intermediate step, conditional on length $j$, the expected $A$ of the other inputs is at most $(1-(1-1/m)/k)^{j-1}$ and they are independent of the distinguished pair. Hence
$$
 W_1(T_dP,T_dQ)\le \frac{6dm}{k}
    \exp[-d(1-1/m)/k] W_1(P,Q)=O(L/m)W_1(P,Q).
 \tag{15}
$$
Completeness gives the unique small-mean fixed point $P_d$. Together with §3 and the zero value at $\delta_1$, this gives $\phi(d)=\min(0,S(d))$.

Coupling Poisson lists at nearby degrees gives $W_1(T_dP,T_bP)\le |d-b|$. Thus $P_d$ is Lipschitz in $d$. Moreover $|\iint K\,d\Delta_1\,d\Delta_2|\le C_k W_1(P_1,Q_1)W_1(P_2,Q_2)$ for $\Delta_i=P_i-Q_i$ by the bounded mixed derivative of $K$ and independent optimal couplings. Integrating (7) along the segment from $P_d$ to $P_b$, and using (15), yields
$$
 |\Phi_d(P_b)-\Phi_d(P_d)|\le C_{d,k} W_1(P_b,P_d)^2.
$$
Consequently the total derivative of $S$ equals (8) at the fixed point, proving (4)'s derivative (one-sided at the endpoints). Strict negativity follows from (11).

Finally put $\bar u=\mathbb E_{P_d}U$. From (9)–(11), $\mathbb E\log(Z/V_1)=-1/(2m)+O(L/m^2)$. Separating $V_1$ and the edge term gives
$$
 \begin{aligned}
 S(d)={}&\log k+\tfrac d2\log(m/k)-\tfrac1{2m}+O(L/m^2)\\
 &+d\left[\mathbb E\log(1+U/m)
       -\tfrac12\mathbb E\log(1+(U+V-UV)/m)\right].
 \end{aligned}
$$
The bracket is $O(\bar u^2/m+\bar u/m^2)=O(m^{-3})$ by independence, $0\le U,V\le1$ and Taylor's theorem. This proves (4); $S$ is positive at $c=2$ and negative at $c=0$. As $\phi$ is nonincreasing and $S$ crosses zero strictly in (3), the identification of $d_k^*$ follows.

**Computability.** Iteration from $\delta_0$ has geometric $W_1$ error bounded by (15). One can truncate each Poisson distribution at any finite level, replacing the output on the tail by $0$, and bound each iteration's additional $W_1$ error by the tail probability (the approximating law remains in the mean ball). Evaluating (2) only needs the first moment of the discarded degree tail for its vertex error, and the law perturbation is bounded by (7) and the Lipschitz constant of $K$. These give arbitrary-accuracy finite upper and lower enclosures; the rate in (4) has derivative in magnitude at least $(1-\bar u)^2/(2k)$. Thus interval subdivision locates the crossing to any desired precision without having to certify signs at an exact tie. The theorem does not supply a numerical starting value of $k$.

# The true exploration hole has second-order signed density loss

**Proof candidate for independent review.** This note removes the quantitative spectral restriction in the [audited common-old-hole surplus comparison](TERMINAL-WEAK-SUPERCRITICAL-COMMON-HOLE-PROPOSALS.md) ([audit](TERMINAL-WEAK-SUPERCRITICAL-COMMON-HOLE-PROPOSALS.md)). The improvement uses the true structural form of the deleted set, a union of neighbor rows and forced roots, rather than an arbitrary host hole. It is deterministic and needs neither a random sample-degree guard nor an average over chosen exploration prefixes.

## 1. Deterministic neighborhood-union bound

Let $G$ be a simple undirected graph on $n$ sites, of mean degree $D\asymp\sqrt n$ and maximum degree $O(D)$. Let $B=1+\max_{x\ne y}|N(x)\cap N(y)|$, $A$ its adjacency matrix, and $M=A-(D/n){\bf1}{\bf1}^{\mathsf T}$. Write $v=n^{-1}\sum_x(d_x/D-1)^2$ and $p_G=D/(n-1)$. Fix *any* processed label set $P$ of size $i$ and any set of forced labels $F$ of size at most $i+1$. Let
$$
                         T=N(P)\cup F,\qquad U=V(G)\setminus T.
$$
For the degree-variance statement suppose also $P\subset T$, as is true of explored sets. Assume $B(i+1)=o(D)$, and put $N=|U|$, $d_U$ its mean degree, $w_U=N^{-1}\sum_{x\in U}(d_x(G[U])/d_U-1)^2$. Then
$$
\begin{split}
 \frac{|d_U/N-p_G|}{p_G}
   &\le C\left[\sqrt{\frac{i+1}{D}v}
                    +B\frac{(i+1)^2}{n}+\frac1n\right],\\
 w_U&\le C\left[v+B^2\left(\frac{i+1}{D}\right)^2\right].
\end{split}                                                     \tag{1}
$$
All constants are uniform over $P,F$. The $o(D)$ hypothesis can be replaced by a sufficiently small constant multiple of $D$.

For the signed term, put $\ell=A{\bf1}_P$ and $e=\ell-{\bf1}_T$. If $\ell_x\ge1$, then $e_x=\ell_x-1$; if $\ell_x=0$, then $e_x=-1$ only at a forced label. By combining distinct row overlaps and using both $\ell-1\le\binom{\ell}{2}$ and $(\ell-1)^2\le2\binom{\ell}{2}$ for $\ell\ge1$,
$$
            \|e\|_1+\|e\|_2^2
          \le C\left(\sum_{\{x,y\}\subset P}c'(x,y)+|F|\right)
          \le C B(i+1)^2.                                    \tag{2}
$$
Here $c'(x,y)$ is the codegree for distinct labels. This inequality is why a maximum sampled degree bound is unnecessary.

Expansion gives
$$
 {\bf1}_T^{\mathsf T}M{\bf1}_T
       =\ell^{\mathsf T}M\ell-2e^{\mathsf T}M\ell+e^{\mathsf T}Me .
$$
The first term is
$\ell^{\mathsf T}M\ell={\bf1}_P^{\mathsf T}A^3{\bf1}_P-
(D/n)(\sum_{x\in P}d_x)^2$. Each entry of the positive $A^3$ is $O(BD)$: in the sum of two-step entries over neighbors of $x$, all terms are bounded by $B$ except possibly the diagonal two-step contribution, of size at most $O(D)$. The rank-one term is $O(Di^2)$ because $D^2\asymp n$. Thus $|\ell^{\mathsf T}M\ell|\le C B D(i+1)^2$. For the cross term,
$$
  M\ell=A^2{\bf1}_P-\frac Dn\left(\sum_{x\in P}d_x\right){\bf1},
      \qquad \|M\ell\|_\infty\le C(D+B i)\le C'D .
$$
The possible diagonal two-step entry is charged by the $D$ term. Apply (2) in $\ell^1$. Finally $\|M\|_{\rm op}\le\Delta+D=O(D)$, so (2) pays the error quadratic. Altogether
$$
                |{\bf1}_T^{\mathsf T}M{\bf1}_T|
                          \le C B D(i+1)^2.                   \tag{3}
$$
No quantitative spectral gap is used in this estimate.

Since ${\bf1}^{\mathsf T}M{\bf1}=0$,
$$
  {\bf1}_U^{\mathsf T}M{\bf1}_U
           =-2{\bf1}_T^{\mathsf T}M{\bf1}
                                     +{\bf1}_T^{\mathsf T}M{\bf1}_T,
  \qquad  \|M{\bf1}\|_2=D\sqrt{nv}.
$$
Also $|T|\le C(i+1)D=o(n)$. Divide by $N^2p_G\asymp nD$ and use $|T|/n=O((i+1)/D)$, (3), and the difference between $D/n$ and $p_G$, proving the first line of (1). For the second, every $x\in U$ lies outside $P$. Its loss of neighbors is at most $\sum_{z\in P} c'(x,z)+|F|\le C B(i+1)$. In particular $d_U\asymp D$. Bound the squared average of $d_x(G[U])-D$ by twice the original variance plus twice the loss bound squared. Centering at the hole's own mean only decreases this squared average, so division by $d_U^2$ proves the claim.

## 2. Application to the actual initiating holes

At the generation cut where a proposed pair's two private paths start, the known label set is exactly $T=N(P)\cup F$. Indeed a full processed neighbor row determines the membership status of all its labels not already known, and the only other operation is to choose and mark a new forced root. All processed nonroots were discovered earlier through such a row, and every processed root belongs to $F$. Thus $P\subset T$. This description holds identically for every feasible conditional history of the count-driven host-label lift, even with a fixed proposal table and the coupling's path disintegrations. The particular sets can be highly nonuniform; (1)–(3) have no probabilistic qualification.

Use the [common-hole exact stationary rate identity, (2)](TERMINAL-WEAK-SUPERCRITICAL-COMMON-HOLE-PROPOSALS.md), namely
$\mathbb E_{\pi_U^{\otimes2}}[c'_U(X,Y)/d_X(G[U])]
=(d_U/N)(1+O(w_U+1/D))$.
If the proposal will be accepted in batch $i$, its initiating cut has at most $i$ processed rows. By (1), the relative difference from $p_G$ is uniformly at most
$$
 C\left[\sqrt{((i+1)/r)v}+v+1/r
                      +B^2((i+1)/r)^2\right],                \tag{4}
$$
since $D\asymp r$. Use the **same initiation-order filtration** as in the audited proof to compare the reference Bernoulli means, not actual-acceptance conditioning. Its per-proposal threshold differences have the proposal denominator $\rho$, which is cancelled by averaging the sparse table. The previous $\omega(i+1)/r$ bound is now replaced by the quadratic term in (4) at each candidate.

For an explicit range fix $a>1/5$, let $0\le\xi=rD/n-1\le\bar\xi=r^{-a}$, and choose
$$
  \max\{3/4,1-a\}<\kappa<\gamma<4/5,\qquad
  t_0=\lceil r^\kappa\rceil,\quad K=\lfloor r^\gamma\rfloor,\quad
  L=\lceil4r\bar\xi+r^{2/3}\log^2 r\rceil.
$$
On the unchanged reference count-list caps, $a_i\le W_0=O(1+r\bar\xi^2+r^{1/3}\log^2r)$ for all $i$, and $a_i\le Cr\log r/i$ for $i\ge L$. Here $a_i$ is the active size at batch $i$. The new sum of relative errors, weighted by $p_G$ per candidate $O(b_0 a_i)$, is bounded, up to fixed logarithms, by
$$
 \begin{split}
  \frac{B^2}{r^3}\sum_{i<K}(i+1)^2a_i
      &\le r^{o(1)}O\!\left(B^2
              (r\bar\xi^5+r^{-2/3}+K^2/r^2)\right)=o(1),\\
 \frac{K W_0}{r}\left[\sqrt{(K/r)v}+v+1/r\right]&=o(1).
 \end{split}                                                  \tag{5}
$$
For the first line use $O(L^3W_0)$ for the early portion and $O(r\log r\,K^2)$ for the late one. For the second use $v\le r^{-1+\zeta}$; this has strict power slack even at the limiting exponents $a=1/5,\gamma=4/5$. As before, the genuine maximum codegree $B\le r^\zeta$ is available with arbitrarily small fixed $\zeta>0$; choose it after $a,\kappa,\gamma$.

All other steps of the audited common-hole proof are unchanged. For orientation: local fresh and path errors cost $r^{o(1)}B^2(r\bar\xi^5+r^{-2/3})$; the proposal collision scale is $r^{o(1)}B^2KW_0^2/r^2=o(1)$ since $\gamma<4a$; the reverse-count KL uses $\gamma<4/5$ and $W_0=o(K^2/r)$; the late cut and remainder use $\kappa>3/4$ and $\bar\xi=o(t_0/r)$. A fixed polynomial spectral estimate is still used only to mix a fixed number of walk steps inside each common hole, and the existing arbitrary positive exponent suffices for that purpose. Its numerical value no longer restricts the range in (5).

Consequently the proposed conclusion for independent checking is
$$
  \text{for every fixed }\eta>0,\quad
 0\le rD/n-1\le r^{-1/5-\eta}
 \quad\Longrightarrow\quad
 d_{\rm TV}\!\left(\mathcal L(G[S]\mid G),
             \mathcal L(G(r,p_G)\mid{\rm triangle\!-\!free})\right)
                        =o_{\mathbb P}(1).                   \tag{6}
$$
The $1/5$ restriction here comes from the local fresh-neighbor/path and integer/late-cut budgets, not a numerical spectral bound. This proof does not address the endpoint $r^{-1/5}$ or larger offsets, nor does it replace the actual density $p_G$ by a nominal one.

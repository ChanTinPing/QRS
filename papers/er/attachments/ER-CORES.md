# ER IV. Removing the unbounded-degree obstruction in the central estimate

We retain [ER II](ER-LOCAL.md), condition on the entire unmarked ordered Poisson tree, and take a joining with the prescribed single laws. This note is independent of the small-overlap cutoff. It removes the exceptional stars at **zero additive error** and supplies a quantitative entropy reserve on their boundary. The remaining bounded-degree star estimates are not asserted here.

Write $I_v=D(\nu_v\|\pi_v^{\otimes2})$ at a vertex and $I_e=D(H_e\|\omega_e^{\otimes2})$ on an incident edge, with the conditional laws in ER II (4). They are mutual informations in this fixed tree. Port reversal identifies the values from the two ends. In particular $I_e\le I_v$. Use $m=k-1,L=\log m,d=2mL+O(L)$ in the range of ER I.

**Lemma.** There is a measurable rerooting-invariant vertex set $C$, determined by the unmarked tree alone, with these properties almost surely for large $k$:

1. Every component $A$ of $C$ is finite. Distinct components have graph distance at least five.
2. Outside $C$ all degrees are in $[d-m/100,d+m/100]$ and every incident directed scalar, in either direction, lies in $[.4/m,.6/m]$.
3. Writing $\partial A$ for the edges leaving $A$,
$$
 \sum_{v\in A} I_v-\sum_{e\subset A} I_e
        \ \ge\ m^{-1.1}\sum_{e\in\partial A} I_e .
 \tag{1}
$$

Consequently the remaining vertices can be partitioned into the outer boundary $U$ and a bulk $V$. Each $u\in U$ is incident to just one edge into $C$, no two vertices of $U$ are adjacent, and every vertex of $V$ has at most one neighbour in $U$. In proving ER II (8) on the complement it suffices to pay the full internal edge charges there and $(1-m^{-1.1})I_e$ on each edge back to $C$. Indeed sum (1) by mass transport on the ordered tree, sharing each finite component's sums uniformly over its vertices. Mass transport follows by counting paths and reversing them under the Poisson factorial identity, first at bounded length and then by monotone convergence. All the vertex and edge terms have finite means.

## 1. Building a finite shield

Call a degree bad when $|D-d|>m/100$. Put
$$
 b(v)=\mathbf1_{\{\rm bad\ degree\}}
     \left\lceil1000(1+\log_m(1+D_v))\right\rceil,\qquad B=1000 .
$$
On every directed side compute nonnegative integer scores from the other incoming scores by the rule
$$
 s(v\to w)=
 \left[b(v)+\max_{u\ne w} s(u\to v)-1+
       B\,\mathbf1_{\{\#\{u\ne w:s(u\to v)>0\}\ge2\}}\right]_+ .
 \tag{2}
$$
Only neighbours are considered; empty maxima are zero. Use the monotone limit from zero boundary, and let $s(v)$ denote the same rule on **all** incoming scores. Also use a larger score $s^+$ obtained by adding $10$ to $B$ and to each positive $b$. Then $s^+\ge s+10$ wherever $s>0$, inductively.

Here are moment details. At any fixed $a>0$ the directed-side expectation $\mathbb E[m^{a s^+}-1]$ is smaller than $m^{-N_0}$ for any fixed sufficiently large $N_0$ (depending on $a,B$), once $m$ is large. For a Poisson variable shifted by any of $0,1,2$, the expectation of any fixed polynomial in $m,D$ on bad degrees is superpolynomially small by Chernoff and Cauchy. This absorbs $m^{a b^+}$ there. If the incoming expectation is $z\le m^{-N_0}$, at a good degree with exactly one nonzero score the new expectation costs at most $D m^{-a} z$. For two or more nonzero scores, bound the exponential of the maximum by the sum over positive candidates and choose one further positive score. Independence costs at most $C D^2 m^{a(B+10)}z^2$ for this term. At a bad degree use the bound $m^{a(b^++B+10)}(1+D z)$ before averaging. Thus for any fixed $a>2$, in particular $a=60$, the induction closes on random directed sides. For smaller exponents use monotonicity from a larger exponent. This proves finiteness on all sides by the same root and path reasoning as ER II.

Initially include all vertices with $s(v)>0$. Then iteratively include each path of length at most four with both endpoints included. Call the union $C$. At every stage, for each included vertex $v$ facing a still excluded neighbour $w$, one has $s^+(v\to w)\ge5$. Initially, if the degree itself is not bad, a positive input other than from $w$ must exist: otherwise $w$ itself had positive original score. A positive input gives at least ten units of enlarged credit even after one step. At a newly included path, enlarged scores travel from both ends into its interior, losing at most one per step. Each new interior vertex facing any neighbour off the path sees both signals and gets the large bonus in (2). This proves the invariant by considering the as-yet-unincluded subpaths between included endpoints. In particular every vertex of $C$ has $s^+(v)>0$ (also directly for new interior vertices).

To see that all enlarged positive components are finite, count simple paths of length $h$ from the root by Poisson factorial moments. The expected number is $d^h$, and in the path expectation the vertices have independent off-path branches and degree $1+\mathrm{Po}(d)$ at the ends, $2+\mathrm{Po}(d)$ inside. Let $M_i$ be the maximum enlarged score from off-path neighbours at vertex $i$ and put
$$
 a_i=b_i^+ + (B+10)\mathbf1_{\{M_i>0\}}+M_i.
$$
The $a_i$ are independent there and $\mathbb E m^{30 a_i}=1+o(1)$ by the moment bound, with Cauchy for the bad-degree factor. Along the path a directed enlarged score is at most $[a_i+\text{preceding score}-1]_+$. In each direction the number of sites with a positive outgoing signal along the path is at most $\sum a_i$, by summing this workload recursion from zero. A site with positive full score either has $a_i>0$ or receives a positive path signal. Thus an all-positive path has $h+1\le3\sum a_i$. Its expected count is at most $d^h m^{-10(h+1)}(1+o(1))^{h+1}$, tending to zero as $h\to\infty$. Local finiteness and rerooting prove the claim.

If $s(v\to w)=0$ then the degree is good and at most one other incoming side has positive score. In the finite-depth scalar iteration from zero such a side with zero score outputs a scalar in $[.4/m,.6/m]$ after at least one update. Indeed all but at most one of its other input scalars are at most $.6/m$ by induction. Using ER I (9) gives
$\beta=(1+o(1))e^{\pm .011}/(2m)$ as upper and lower bounds, uniformly since the length is $2mL+O(L)\pm m/100$ up to a bounded shift. The same estimate holds if up to three exceptional inputs are allowed. For $s(v)=0$ every incoming side has score at most one; such a side still has good degree and at most one positive other input. This proves assertion 2 and the separation follows by closure.

One path property will be used repeatedly. Along any path $v_0,\ldots,v_h$ ending outside $C$, sum the original credits $b(v_i)$ and the bonuses in (2) for the forward scores at $0\le i<h$. Their sum is at most $h+1$: the final incoming score at $v_h$ is at most one, and each update loses at most one. Call a vertex on this path exceptional for the forward step if it receives any of these credits or bonuses. Their count $g$ is at most $(h+1)/1000$, and
$$
 \prod_{\substack{i<h\\\rm bad\ degree}}(1+D_{v_i})\le m^{(h+1)/1000}.
 \tag{3}
$$
At a nonexceptional forward step the degree is good and all but at most one off-path incoming scalar lie in the regular band.

## 2. Entropy of a splitting error in one vertex

We use squared Hellinger distance $h^2(P,Q)=\sum(\sqrt P-\sqrt Q)^2\le D(P\|Q)$. The following elementary tensorization allowance is enough. Let $P$ be a product measure on $j\le3mL$ positions, and $Q=P(\cdot\mid E)$ with $P(E)\ge m^{-6}$. Suppose every one- or two-position marginal has density $1+O(1/m)$ against the corresponding product marginal, uniformly on the support. For arbitrary $R\ll Q$,
$$
 \sum_i h^2(R_i,Q_i)\le C L\, D(R\|Q).
 \tag{4}
$$

Here is a proof. Set $f_i=(R_i-Q_i)/(R_i+Q_i)$ pointwise with $0/0=0$, $V_i=\sum(R_i-Q_i)^2/(R_i+Q_i)$, $V=\sum V_i$, and $F=\sum_i(f_i-\mathbb E_Q f_i)$. We have $h^2(R_i,Q_i)\le V_i\le2h^2(R_i,Q_i)$, $\mathbb E_R F=V$. By ordinary product entropy tensorization and the Hellinger triangle inequality,
$$
 V\le 4(D(R\|P)+D(Q\|P))
     \le4D(R\|Q)+48 L.
$$
We may assume $V\le100 L$. The bounded one- and two-position density errors give
$\mathbb E_Q F^2\le C(1+j/m)V\le C L V$:
each diagonal is at most $V_i$ and each cross term is bounded by $C\sqrt{V_iV_j}/m$. Under $P$, $\operatorname{Var}F\le C V$ and $|\mathbb E_P F|\le C\sqrt{j V}/m$. Moreover
$$
 \mathbb E_P F^2 e^{|F|/2}\le C V e^{C(1+V)} .
$$
Indeed centre the independent bounded summands under $P$; at either tilt $\pm1/2$ each log mgf, its first derivative in absolute value, and its second derivative are bounded by a constant times its variance, by boundedness. Differentiate the product twice and include the stated mean shift. Thus on $|F|>A L$, for $|t|\le1/4$, $\mathbb E_Q[F^2 e^{|tF|}\mathbf1_{\{|F|>A L\}}]\le C V$ by $P(E)^{-1}\le m^6$ and a sufficiently large fixed $A$. On the complementary event use the second-moment bound at $t=c/L$ with sufficiently small fixed $c$. Taylor's formula gives $\log\mathbb E_Q e^{tF}\le C' t^2 L V$ with $C'$ bounded for $c\le1/A$. The entropy test $tF$ proves (4).

In the tree, fix an entering parent-edge state in one replica. If the output toward the parent is $y$, the other inputs are independent with their given scalars, conditioned on having centre $y$; the letter from the parent adds no further condition on them. For $y$ hard, first condition each input to avoid $y$, then ask that all other letters occur. At a good degree with at most three out-of-band scalars this event has probability $1-O(1/m)$ even after prescribing two positions, by a union bound. For $y=*$ the event of at least two missing colours has probability $\Theta(m^{-2})$. Prescribing up to two positions changes the event probability relative to omitting those positions by a factor $1+O(1/m)$: given at least two missing colours in the remaining inputs, a uniformly selected missing pair is symmetric, so it avoids the prescribed hard letters with probability $1-O(1/m)$. These estimates also hold if no parent is given and the inputs are simply conditioned on validity (use a single symmetric missing colour). Consequently (4) applies to the two-replica product conditional law in every such vertex, including a root with no parent. This assertion requires no lower bound on the exceptional input probabilities.

## 3. Transmission through consecutive vertices

Order a single incident state as $(x,y)$, with $x$ coming from the preceding vertex and $y$ sent back by the current vertex. The one-step kernel $K$ in the reference law sends this to $(x',y')$ towards the next vertex in the same convention. Its second output $y'$ has distribution depending only on $y$. At a nonexceptional step:
* The total variation distance of $y'$ as $y$ changes is $O(1/m)$. Indeed §2 gives the one-position estimate, allowing for conditioning to avoid one forbidden letter of mass at most $1/k$.
* With $y$ fixed, the variation in the full output law as $x$ changes is $O(1/m)$. Couple the other inputs identically. At hard $y$, a change can matter only when $y'$ is the unique occurrence of a colour specified by one of the two possible $x$'s. Its probability is at most $C/m$ even without requiring uniqueness. At $y=*$, removing $y'$ leaves at least two missing letters. To cause a change, one of the specified $x$'s must be in a missing pair when just two letters are missing after this removal. The event of centre $*$ of the original other inputs is colour symmetric, so that probability is $O(1/m)$.

For a stochastic kernel $K$ write $\delta(K)$ for the maximum total variation distance between its rows on supported inputs. Along $s\ge1$ consecutive nonexceptional steps,
$$
 \delta(K_1\cdots K_s)\le (C/m)^{s-1}
 \tag{5}
$$
with an absolute $C$. Indeed variation of the second marginal contracts by $C_0/m$ each step. The full variation at the next step is at most the preceding second-marginal variation plus $C_0/m$ times the preceding full variation: couple the second coordinates maximally, with full equality also maximal inside their common mass. Iteration gives at most $(s+1)(C_0/m)^{s-1}$, absorbed in (5) for $s\ge2$; for $s=1$ use one. Across $g$ arbitrary exceptional steps in a path of $s$ transitions this gives the upper bound $(C/m)^{\max(0,s-1-2g)}$ by splitting into runs.

We use two consequences for a pair of replicas. For any $P,Q$ one has
$h^2(PK,QK)\le\delta(K)h^2(P,Q)$.
Indeed every divergence
$\sum(P-tQ)_+-(1-t)_+$ contracts by this factor: separate the positive and negative parts of $P-tQ$ and use the row variation bound on their normalized images. Integrating with the nonnegative second derivative of $(\sqrt t-1)^2$ gives the assertion (or approximate the convex function by broken lines). For two couplings of the **same fixed single marginals**, therefore,
$$
 h^2(PK^{\otimes2},QK^{\otimes2})
       \le\delta(K)^2 h^2(P,Q).
 \tag{6}
$$
Apply the contraction in the first coordinate conditionally on the second, whose marginal agrees; then in the second conditionally on the resulting first, whose marginal also agrees.

At just one ordinary step, (5) by itself would be too wasteful. For arbitrary inputs $P,Q$ on the pair of port states, let $P_{yy},Q_{yy}$ be the distributions of both second coordinates. Then
$$
 h^2(PK^{\otimes2},QK^{\otimes2})
 \le C h^2(P_{yy},Q_{yy})+\frac C m h^2(P,Q).
 \tag{7}
$$
Keep the two second coordinates as extra outputs. Given them, the two-coordinate channel from the remaining letters has row variation $O(1/m)$ by the second bullet and the product coupling. Decompose the joint squared Hellinger distance into the marginal squared Hellinger plus the conditional squared Hellingers weighted by the geometric means of the marginal masses. Apply the conditional contraction and then drop the extra outputs, proving (7).

## 4. Summing the splitting errors

Root a finite component $A$ arbitrarily. At its root put $J_v=I_v$, and elsewhere let $J_v=I_v-I_{e_{\rm in}}$ for the edge entering from its parent. These are nonnegative and sum to the left side of (1). At a nonroot vertex, $J_v$ is the conditional KL divergence of the two words, given the entering port pair, from the two independent reference words with these entering ports. At the root use the unconditional formula.

For any child edge $e$ (including an exit edge) let $P_e$ be its actual pair law and $P_e^-$ the law obtained from the actual entering pair distribution by propagating the independent reference kernels at $v$ (at the root, simply the product reference law). Both have the prescribed single marginals. By projection and (4),
$$
 \begin{aligned}
 h^2(P_e,P_e^-)&\le J_v,\\
 \sum_{e\ {\rm child}} h^2((P_e)_{yy},(P_e^-)_{yy})&\le C L J_v
          &&\text{at a good vertex as in §2}.
 \end{aligned} \tag{8}
$$
For the second line, $y$ on a child edge is exactly the child's letter entering the current word. Apply (4) conditionally on the entering pair and use joint convexity to average.

For any exit edge, telescope from the actual law to the product reference by propagating each local difference $P_e$ versus $P_e^-$ forward along the path by the product kernels. This is an exact telescoping of **single-edge laws** and uses no Markov assumption on the joining. Apply the Hellinger triangle inequality, then weighted Cauchy with weights $2^{-h}$, where $h$ is the number of edges from the splitting vertex to the outside endpoint. Thus its squared Hellinger distance is at most the sum of $2^h$ times the propagated squared distances. The external edge has both scalar parameters in the regular band; every positive single port has mass $\ge c_0/m^2$. Hence $I_e$ there is at most $C L$ times the squared Hellinger distance, by the bounded log likelihood ratio of any probability to this product reference and the scalar inequality $x\log x-x+1\le C(1+\log_+x)(\sqrt x-1)^2$.

Sum these bounds over all exits by the splitting vertex $v$. For $h=1$ there are at most $3mL$ children by (3) and the degree rule, so the unweighted Hellinger sum is $O(mL)J_v$. For $h=2$ both vertices traversed receive no degree credit or bonus. At $v$ all but at most two incoming scalars are in band, because the forward score sees at most one positive input. Apply (7) with (8), allowing at most $3mL$ choices for the second edge per first. This costs at most
$$
 C mL\left[LJ_v + m^{-1}(3mL)J_v\right]=O(m L^2)J_v.
$$
This one-step treatment avoids paying a spurious factor of the branching degree.

For $h\ge3$ there are at most $(3mL)^h m^{(h+1)/1000}$ such paths from a fixed vertex. Indeed each has at least the reciprocal of this quantity as probability under choosing a uniform child at each step by (3), with paths stopped at exit. By (5)–(6) with $h-1$ transitions each costs at most
$$
 (C/m)^{\,2h-4-4(h+1)/1000} J_v .
$$
Thus even with the $2^h$ weights and the final factor $C L$, their sum is at most $m^{1.05}J_v$ for sufficiently large $m$: the first term has power $m^{1.02}$ times a power of $L$ and the geometric ratio tends to zero. Including $h=1,2$ bounds the total by $m^{1.1}J_v$. Sum over $v$ to prove (1). $\square$

**What is left.** Outside $C$, the vertex-specific fields are all in a constant-width band on scale $1/m$ and the degrees are regular up to $\pm m/100$, not exactly equal. A vertex in $U$ can condition on its designated edge and subtract its full mutual information by the chain rule, retaining the $m^{-1.1}I_e$ reserve of (1). In particular one must not simply discard an exceptional positive fraction or assume a uniform positive lower bound on every cavity letter probability throughout the Poisson tree.

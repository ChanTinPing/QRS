# ER II. The quenched warning exponent by finite trees and ordinary pairings

We obtain the exact first exponent and formulate the remaining low-overlap inequality. The other overlaps are handled separately. We do **not** assume a continuous scalar recursion can be imposed as an exact finite-graph constraint.

Throughout $m=k-1$, $L=\log m$, $k$ is sufficiently large and fixed, $d=(2k-1)\log k-c$, $0\le c\le2$. Use the small-mean law $P_d$, update $\beta$, vertex normalization $Z$, edge normalization $q$ and rate $S=S(d)$ of [ER I](ER-OPTIMIZER.md). Put $\vartheta_u(*)=u,\ \vartheta_u(i)=(1-u)/k$, and $B(x,y)=1$ unless $x=y$ is a hard colour, when $B=0$. All logs are natural.

## 1. Reference process

Take an ordered Poisson Galton–Watson tree. Its root has $D\sim\mathrm{Po}(d)$ ordered sockets. At a vertex reached across a socket there are $1+\mathrm{Po}(d)$ sockets with the back socket uniformly located, independently; the others have independent descendant trees. Thus the two sides of a directed edge under the socket-biased law are independent such cavity trees, each including the position of its back socket. The expectation of a directed-edge function is the expected sum over all root sockets divided by $d$, by $j\Pr(D=j)=d\Pr(D=j-1)$.

For each oriented edge $v\to w$ define $u_{v\to w}$ by updating $\beta$ on the incoming scalars to $v$ other than from $w$. There is a canonical measurable solution from the unmarked tree alone: initialize the boundary at zero at distance $t$, then let $t$ grow. On a random directed side the mean absolute difference of consecutive iterations contracts by (15) of ER I (its proof works with any coupled pair used independently in the subtrees). These differences are summable, giving almost sure and $L^1$ convergence. The limit has law $P_d$. This works simultaneously at every edge by first constructing the messages from descendants, then computing the remaining ones successively down from the root.

A valid ordered word consists of incoming letters missing at least one hard colour. Its centre is the unique missing colour if exactly one is missing, and $*$ otherwise. The output on each socket is the centre computed after omitting that socket. A **warning assignment** is a choice of valid words such that every port $(x,y)$ (outgoing, incoming) is matched to $(y,x)$. No scalar labels are imposed on the finite graph.

Conditional on the whole unmarked tree $T$, let $\pi_T$ at a root $v$ be the law of independent inputs $\vartheta_{u_{i\to v}}$ conditioned on validity. Its port on $e=(v,w)$ has law
$$
 \omega_e(x,y)=
 \frac{\vartheta_{u_{v\to w}}(x)\vartheta_{u_{w\to v}}(y)B(x,y)}
      {q(u_{v\to w},u_{w\to v})}.
 \tag{1}
$$
Indeed excluding the socket gives the first factor conditionally on validity of the smaller list, and adding the input uses ER I (5). This port law agrees under reversal. Hence there is a consistent conditional Markov law on the whole tree: draw the root word, then independently the neighbouring words given the required reversed port, and continue. Zero-mass states are never required. Its conditional probability on a finite connected set is the product of star probabilities divided by those of the internal ports, on compatible states. This proves rerooting consistency and conditional independence across a cut given the port and unmarked tree. Call the resulting law $Q$. It is invariant under colour permutations.

## 2. Two local entropy quantities

Let $T_t$ contain the root degree and all incoming **unmarked** half-tree histories of depth $t$. Depth zero is empty; depth $t+1$ consists of a degree, a back-socket position, and the ordered depth-$t$ histories of the other incoming branches. Let $U_t,V_t$ be the two depth-$t$ histories at an oriented edge. At a root socket its outgoing history is computable from $T_t$. The same definitions apply to multigraphs by nonbacktracking unfolding.

For a consistent law $\mathcal N$ with this unmarked tree marginal, recording one or two replicas of warnings, put
$$
 A_t(\mathcal N)=H_{\mathcal N}(W\mid T_t)
      -\frac d2 H_{\mathcal N}(X,Y\mid U_t,V_t).
 \tag{2}
$$
Here $W$ is the root word or pair of words, and $X,Y$ the two labels on a directed edge (label pairs for two replicas), under socket bias. We require consistent reversal and rerooting; in particular any subsequential local limit of empirical laws with this unmarked limit and uniformly integrable degrees suffices. The entropies are bounded by $2d\log(k+1)$ and $4\log(k+1)$ respectively. Increasing the histories and truncating large root degrees gives a limit $A_\infty$ with the full unmarked tree revealed.

**Single law.** We have
$$
 A_\infty(Q)=\mathbb E\log Z(\mathbf u)-\frac d2\mathbb E\log q(U,V)=S.
 \tag{3}
$$
For the root use the log likelihood $\sum_i\log\vartheta_{u_i}(y_i)-\log Z(\mathbf u)$. At the edge use (1); both letter terms cancel the root sum by socket averaging and reversal. The identities on positive supports are integrable: the port probability of any single letter is bounded above by its $\vartheta$ weight divided by $1-1/k$, and normalizations have linear log bounds in the degree.

**Pair law.** Suppose both single marked marginals are exactly $Q$. Write $\nu_T$ for the conditional law of both root words given $T$, and $H_e$ for that of their ports given the full unmarked oriented edge tree. Then exactly
$$
 A_\infty(\mathcal N)=2S+\mathcal F(\mathcal N),\qquad
 \mathcal F(\mathcal N)=
 \frac d2\,\mathbb E_{\rm edge}D(H_e\|\omega_e^{\otimes2})
       -\mathbb E_{\rm root}D(\nu_T\|\pi_T^{\otimes2}).
 \tag{4}
$$
This is the conditional mutual information identity. In particular one cannot just take the divergence of a single averaged port table here.

Moreover $A_t$ is **nonincreasing** in $t$. The [finite proof](ENTROPY.md) uses an explicit reversal on pointed outcomes. It allows arbitrary dependence of the words across the replicas. Reveal the last layer of each incoming half-tree independently given $T_t$. The vertex entropy drop is the information about all new layers given $T_t$, at least the sum of the separate informations by conditional independence. In each summand retain just the corresponding port in place of the entire word. The old conditioning consists exactly of the old incoming history and the *one-step-longer* outgoing history, since the back position is recorded. The edge entropy drop is the information about the two new layers given both old sides, at most the sum of the two informations each also conditioned on the other new layer, by independence of the sides. Socket averaging and reversal prove the claim. This monotonicity concerns the uncentred (2), **not** automatically the difference of the pair and two single expressions.

## 3. Exact counting and an upper bound for every pair limit

For a finite bound with explicit polynomial losses, see [Counting by replacing one label](TYPES.md).

Use an ordered-socket configuration model on $n$ vertices with prescribed degree frequencies $f^{(n)}$ tending to $\mathrm{Po}(d)$ with convergence of the first moment, and even total $N$. The degrees may be assigned to labelled vertices in any fixed way. A vertex records $T_t$ and its word(s), and hence also all outgoing histories at depth $t$. A socket records both histories and both letters. The sole intervertex constraint is reversal of this socket record: the recursive histories then agree with the actual nonbacktracking unfolding by induction on depth. There is **no multiplicity of history assignments**.

For fixed finite alphabets let $\rho$ be the empirical vertex record and $\sigma$ the socket record. The expected number at this profile has log divided by $n$ equal to
$$
 H(\rho)-H(f^{(n)})-\frac{N}{2n}H(\sigma)+o_n(1)
 \tag{5}
$$
on feasible integral profiles. The multinomial factor within each degree gives the first difference. For every non-self unordered pair of opposite socket classes of count $b$, multiply by $b!$; for a self class of even count $b$, multiply by $(b-1)!!$. Divide by $(N-1)!!$ and use Stirling. The number of profiles is polynomial at fixed alphabets.

At a Poisson tree limit the unmarked entropy cancels exactly:
$$
 H(T_t)=H(D)+dH(U_t),\qquad H(U_t,V_t)=2H(U_t).
 \tag{6}
$$
Thus (5) limits to (2). The same cancellation holds at any bounded-degree distribution using its size-biased independent excess law.

Here are details for using (5) as an upper bound with unbounded degrees. At fixed $t$ truncate every positive-depth half-history rooted at degree $>K$ to a special symbol; for a vertex of such degree keep the degree and its list of incoming truncated histories and letter(s). Its outgoing history is the special symbol at positive depth. The choices at these vertices are bounded by $\exp(C_{K,t}\sum_{j>K} j n_j)$ where $C_{K,t}\le C_{k,t}(K+1)^{t+1}$ by recursion on the finite alphabet size. The socket record alphabet remains fixed, so its factorial bound is unchanged. First let $n\to\infty$ and then $K\to\infty$: the limiting Poisson tail makes the allowance vanish. The unmarked entropies at fixed $t$ are finite by (6), so the truncated entropies converge as well. Consequently the upper exponential rate of the number of assignments or pairs with any prescribed local limit is at most $A_t$ for every $t$, hence at most $A_\infty$. For restrictions with several possible limits, extract one common maximizing subsequence by binning a slowly growing list of bounded local frequencies with shrinking mesh. The number of bins can be made $\exp(o(n))$; tightness follows from the specified unmarked local limit and finite alphabets of decorations on each finite tree. Apply the fixed-$t,K$ bounds within this subsequence. Extra restrictions not recorded in the histograms are permitted.

## 4. Attaining the planted single law

First replace $\mathrm{Po}(d)$ by its truncation conditioned on $D\le K$ for $K$ large at fixed $k,d$. The excess distribution is $\mathrm{Po}(d)$ conditioned on being at most $K-1$. Use this **excess** law for the scalar recursion only, and the original truncated degree law at the root. The small-mean invariant ball and contraction of ER I persist for sufficiently large $K$: uniformly in the input law the mean error is bounded by the discarded probability, and the coupling estimate before the Poisson average in (15) is bounded by $6mj(1-(1-1/m)/k)^{j-1}/k$ at positive length $j$. Thus the fixed laws converge in $W_1$ and the rooted processes converge locally to $Q$. For the latter assertion first approximate the scalar fields by a common finite depth using the uniform geometric error in mean, and then pass to $K\to\infty$ at that depth. On any bounded rooted exploration apply the conditional star and port formulas from §1, cutting off positive denominators away from zero; discarded small-mass ports have correspondingly small probability under the conditional law. The degrees in bounded-radius explorations are tight by the bounded moments. The single rates converge by the linear integrable bounds in (3).

At fixed $K,t$ take the actual one-star and socket profiles of this truncated reference in (5). They satisfy all linear reversal and degree equations, including normalization. Approximate by rational profiles on the same support, since a rational polytope has dense rational points on each nonempty face. Here the degree frequencies too are allowed to approximate the truncated law. Multiply by an even common denominator to ensure integrality and even self counts. For all $n$ use the largest fitting multiple and fill the bounded remainder by isolates with empty word. Conditional on this profile, match reversed classes uniformly. The expected count is given by (5) up to the arbitrarily small rounding error.

The local limit in this counting measure is the Markov gluing of the finite profiles. For any bounded exploration, a repeated socket or vertex has probability $O(1/n)$ on the fixed positive classes; the next word is sampled from the target record conditional on the reversed port. Two bounded explorations likewise prove concentration of bounded local frequencies. Taking rational tolerances to zero yields the gluing of the exact depth-$t$ reference profiles.

As $t\to\infty$, these gluings converge locally to the full truncated reference. To verify this start at a terminal vertex of a fixed finite exploration. Its conditional expectation for a bounded word test given the entering edge histories and port is the conditional expectation in the reference itself. It converges in $L^1$ by the increasing-history martingale theorem. Induct up the finite tree: given the vertex record, multiply the child conditional expectations and the vertex test. The error from replacing each child function by its full-limit version is $o(1)$ in $L^1$, since the exact-profile distribution of each child edge record is the one in the reference (sum over the at most $K$ children by socket averaging). The remaining conditional expectation converges again by the martingale theorem. The reference product rule for the full-limit functions is precisely the conditional independence in §1. This treats indicator tests of any fixed finite pattern at fixed $K$ before letting $K$ grow.

Taking a slow diagonal in $K,t$, rational accuracy, number of tested local patterns and $n$, choose degree laws $f^{(n)}$ and shrinking local tolerances so that, for $Z_n$ counting exact warning assignments whose empirical marked rooted neighbourhoods agree with $Q$ within these tests,
$$
 \frac1n\log\mathbb E Z_n\longrightarrow S,\qquad
 f^{(n)}\longrightarrow\mathrm{Po}(d)
 \quad\text{with convergence of all fixed moments}.
 \tag{7}
$$
The lower limit follows from the construction; the upper limit follows from §3. The maximum degree may grow slower than $\log\log n$, and we include convergence of $\sum_j f_j^{(n)}\log(j!)$. This histogram has probability $\exp(-o(n))$ for a list of $N$ independent uniform vertex names paired consecutively: its probability is
$$
 \frac{n!}{\prod n_j!}\frac{N!}{n^N\prod(j!)^{n_j}},
$$
whose log rate tends to zero by the Poisson formula and moment convergence. Hence a subexponential success estimate in this model suffices for the ordinary sparse random graph. Degrees may equivalently be assigned by uniform permutation of this histogram.

## 5. Precise remaining central inequality

The desired statement at some fixed sufficiently small $\eta>0$, for all sufficiently large $k$, is
$$
 \boxed{\quad
 \max_{i,j\in[k]}\Pr_{\mathcal N}(C_1=i,C_2=j)\le\eta/m
              \quad\Longrightarrow\quad
 \mathcal F(\mathcal N)\le0 .
 \quad} \tag{8}
$$
Here $C_1,C_2$ are the two root centres, $\mathcal N$ ranges over joint marked tree limits with the prescribed single laws $Q$, and $\mathcal F$ is (4). The overlap is **averaged over the tree**, not conditioned on a particular degree or history. Only actual joint local limits are needed. The independent coupling given the unmarked tree attains equality. By §3 this inequality, if established, gives the second-moment exponential rate bound $2S$ in the low region, with no Gaussian or lattice-prefactor requirement.

Separate pruning concerns the complementary region. In contrast to the regular model, it suffices here to obtain an approximate colouring with $o(n)$ conflicts with probability $\exp(-o(n))$: bounded differences gives vanishing conflict density, and [South, Window Transfer, §5](WINDOW-TRANSFER.md) transfers this to colourability at every strictly smaller density. Formula (8), not the one-sided result in ER I or the mere appearance of the Gibbs recursion, is the central outstanding step of this approach.

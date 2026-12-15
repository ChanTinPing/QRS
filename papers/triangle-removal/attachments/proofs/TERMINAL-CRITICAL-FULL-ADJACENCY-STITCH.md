# Complete adjacency at the critical point: the late surplus stitch

**Status:** proof candidate for independent audit, including its two late-cut inputs. This concerns the exact labelled induced graph of a uniform vertex sample of the genuine terminal host, at its actual density.

Let $G$ be the terminal graph on $n$ vertices, $D=2e(G)/n$, $p_G=D/(n-1)$, and $S$ an exact uniform $r$-subset with an independent uniform labelling by $[r]$. For every fixed $L<\infty$, the claim is
$$
 \sup_{\substack{r\in\mathbb N\\ |rD/n-1|\le Lr^{-1/3}}}
 d_{\mathrm{TV}}\!\left(\mathcal L(G[S]\mid G),\
       G(r,p_G)\mid\{\text{triangle-free}\}\right)
       \xrightarrow{\mathbb P}0.                                      \tag{1}
$$
The supremum can equivalently be replaced by any admissible host-measurable choice of $r$; all bounds below are uniform on the stated density window. This is an entire labelled adjacency comparison, rather than comparison of only the exploration forest or only its macroscopic components. The reference uses the actual host parameter $p_G$, not a nominal replacement.

There are two inputs. The late conditional remainder gives full labelled adjacency TV for the genuine residual at an empty FIFO cutoff $t_0\le\tau\le2t_0$, $t_0=\lfloor r^{3/4+\epsilon}\rfloor$, averaged over the genuine fine cutoff history. The late integer lift gives the labelled fine exploration trace with ordinary ER integer counts to $K=\lfloor r^\gamma\rfloor$, $2/3<\gamma<4/5$, up to TV $o(1)$. Choose fixed $0<\epsilon<1/20$ and $3/4+\epsilon<\gamma<4/5$. The new argument compares the *whole growing set* of discrete surplus positions up to this last $K$. No bounded-intensity factorial or Poisson truncation is used.

## 1. Set-up and candidate positions

It suffices to work on the high-probability deterministic host conditions of the two inputs. Write $B=1+\max_{u\ne v} c'(u,v)$, where $c'$ is the codegree with diagonal zero, and $v=n^{-1}\sum_{u}(d_u/D-1)^2$. Use $D\asymp r$, $n\asymp r^2$, $B\le r^\zeta$, $v\le r^{-1+\zeta}$, and polynomial-rate near-regularity and normalized spectral mixing. The constant $\zeta>0$ can be chosen arbitrarily small after fixing $\gamma$. Fix a mixing length $s_0\ge2$ so that $P^s(u,z)=\pi(z)(1+O(r^{-10}))$ for $s\ge s_0$, where $P(u,z)=A_{uz}/d_u$ and $\pi(u)=d_u/(nD)$.

In the lifted reference, first draw the entire ordinary ER offspring and restart list $\mathcal F$, then assign actual host labels using the exact genuine rule given each integer count. This rule orders the children uniformly without replacement from the fresh neighbors of their processing parent, records the other neighbors as negative, and chooses an unseen root uniformly at a restart. A common superpolynomial error permits capping offspring by $b_0=\lceil\log^2 r\rceil$. With probability $1-o(1)$ the abstract list has at most
$$
 W=\lceil C\sqrt K\log r\rceil \quad\text{active positions},\qquad
 J=\lceil C(\sqrt K\log r+K^2/r)\rceil \quad\text{roots}.          \tag{2}
$$
These are the ordinary ER bounds in the late integer lift. In §§1–3 fix such a list. Total discovered vertices are $O(K)$. The number $m_i$ of fresh neighbors of the parent $x_i$ satisfies
$$
 0\le d_{x_i}-m_i\le C B K,\qquad m_i\asymp D                 \tag{3}
$$
uniformly over the latent histories. This counts losses to previous neighbor rows by codegrees and losses to forced labels by their number.

A possible old-queue surplus edge is named by (batch $i$, child rank in batch $i$, older active position $y$ other than the parent). In ordinary ER the indicators of all these distinct pairs are independent Bernoulli($p_G$) given $\mathcal F$. To see this when indices and counts are random, expose only edges from each processed vertex to its then-undiscovered positions. The surplus pairs use none of these bits, are named by the resulting history and independent order randomization, and never affect later discovery. There are also possible edges between two children in the same batch. They are impossible in the triangle-free host and their reference probability is at most $p_G\sum_i\binom{b_i^{\mathrm{off}}}{2}\le C K b_0^2/r=o(1)$; here $b_i^{\mathrm{off}}$ is the prescribed offspring count. This lists every revealed sampled edge besides the discovery forest: when the later endpoint is discovered, the earlier one is either processed (in which case the edge would already have caused discovery, or is its parent edge), still active, or its batch sibling.

Discard old-queue positions if the processing parent has depth $<s_0+1$, or its genealogical distance to the other endpoint is at most a fixed $C_*$. Choose $C_*$ above both $2s_0+2$ and the maximum diameter of a single small reduced ancestral piece in the three-mark domination below. The number discarded is at most
$$
 r^{o(1)}(J W+K).
$$
Indeed each abstract root has only $r^{o(1)}$ descendants to fixed depth, and every vertex has only $r^{o(1)}$ vertices within a fixed genealogical distance, by the offspring cap. Per-position probability is at most $CB/r$ in the genuine conditional lift by (3), and $O(1/r)$ in ordinary ER. Thus the discarded contribution is
$r^{o(1)}B(K/r+K^{5/2}/r^2)=o(1)$. Only retained positions are used from now on.

## 2. Replacing the fresh-neighbor marks by raw marks

For each retained position $e=(i,b,y)$, set $w_e=c'(x_i,Y)/D$, where $Y$ is the host label of $y$. The parents and older active vertices are known just before the batch. A raw mark is categorical in batch $i$: select $e$ with probability $w_e$, or no mark with the remaining probability. The total nonzero probability is at most
$$
             \beta=CB b_0 W/r=o(1).                           \tag{4}
$$
The raw mark may be coupled to the true child selection: first produce the exact genuine child labels, then randomize the raw mark using a disintegration of a one-step maximal coupling with the genuine surplus set. Subsequent fine label kernels are left unchanged even given the older raw marks. This holds because the raw coins up to a batch are functions of then-current and prior label choices plus fresh independent randomness. Thus the raw law in the enlarged filtration still has its stated predictable probabilities.

In a single batch let $v_e=c'_{\rm fresh}(x_i,Y)/m_i$ be the genuine marginal. The total variation cost at this batch is at most a constant times
$$
 \sum_e|v_e-w_e|
 +\mathbb E\!\left[|\mathcal M_i|
                  {\bf1}_{\{|\mathcal M_i|\ge2\}}
                         \mid\text{fine past},\mathcal F\right].       \tag{5}
$$
This follows by matching masses of the no-mark and singleton states and charging the multi-mark mass. We show that the sum of expectations is $o(1)$, uniformly in the fixed lists (2).

We use two positive bounds from the fixed-count ancestral domination in the integer lift, §2. A single abstract vertex has label marginal bounded by $C/n$. Three distinct abstract vertices with $x,y$ at genealogical distance $>C_*$, or in different roots, have expected triple codegree at most $CB/r$. For the latter, take the reduced ancestral forest of the three marked roles, separate at edges of length at least $s_0$, and apply product domination by the resulting pieces. All retained short edges in one piece total a bounded length (finitely many reduced edges for three marks), so $x,y$ cannot occupy one sole mark-containing piece together with the third role. Some piece therefore contains one marked role only. Its label marginal is comparable to uniform under the positive dominating product, regardless of the labels of the other two pieces/roles. Averaging over that one role gives $C(D/n)c'(u,v)\le C B/r$ for any fixed distinct labels of the other two roles. If the dominating product gives the *same* label to distinct marked roles, evaluate the integrand as zero on that coincidence before domination; the genuine labels are distinct. Dropping additional restrictions on the singleton after treating the other two as distinct only increases the bound.

**Missing fresh neighbors.** A lost common neighbor of $x_i,Y$ must be in an earlier processed neighbor row or be a separately forced earlier root. A forced root of a completed component has no sampled edge to any later component: its neighbor query earlier either selected the positive label, which then belonged to the earlier component, or marked it negative. In the current component any sampled neighbor of its forced root was discovered at depth one by the same argument. The retained parent has depth $>1$, so a separately forced label does not eliminate a common neighbor here. Every other earlier known positive label was queried in a processed row. Consequently the missing-fresh cost is bounded by the sum of $c_3(x_i,Y,Z)/m_i$ over prior processed labels $Z$, over the retained old positions, and over child ranks. The three roles are distinct. The preceding bound gives
$$
       O\!\left(b_0 K^2W B/r^2\right)=o(1).                  \tag{6}
$$
For the difference of denominators after restoring all common neighbors, (3) gives a relative cost $C(|g(x_i)|+BK/r)$, $g(x)=d_x/D-1$. The one-role marginal bounds $\mathbb E|g(x_i)|\le C\sqrt v$. The sum of this part of (5) is at most
$$
             C K b_0 W(B/r)(\sqrt v+BK/r)=o(1).             \tag{7}
$$

**Multiple marks.** If two old-queue positions are hit by the same child, their conditional joint probability is at most $c_3(x_i,Y_1,Y_2)/m_i$. The retained distance condition on $x_i,Y_1$ and the three-mark estimate bound the sum over such pairs by $C K b_0 W^2 B/r^2=o(1)$. If two different child ranks each have at least one mark, the union of all potential hit-neighbors has size at most $BW$. The two ordered children are drawn without replacement, so the probability is at most $(BW)^2/(m_i)_2$. Summing over ranks and batches costs $C K b_0^2 B^2W^2/r^2=o(1)$. To pass from these pair counts to the second term in (5), for a mark set of size $\ge2$, sum the excess within each marked child plus twice the number of pairs of marked children, with a factor at most two on the within-child excess. These excesses are bounded by the counted pairs. This proves the needed $o(1)$. Equations (6)–(7) and the same-child and different-child bounds all hold for $\gamma<4/5$ and sufficiently small fixed $\zeta$. A sequential coupling or the union bound for its conditional mismatch costs now replaces the genuine surplus set by the raw set, jointly with the integer list.

## 3. Delaying mark conditioning avoids a growth-order Janossy estimate

For clarity, the following bounded-hazard inequality has no graph input. Let $V$ be a vector of nonzero probabilities with $\ell^1$-norm at most $\beta$. Let $\mathcal H$ be older information and let $Z$ be a recent record with a distinguished all-empty value $0$. Then
$$
 \mathbb E\big\|\mathbb E[V\mid\mathcal H,Z]
                     -\mathbb E[V\mid\mathcal H]\big\|_1
                  \le 4\beta\,\Pr(Z\ne0).                    \tag{8}
$$
Given $\mathcal H$, write the old mean as the mixture of its conditional means under $Z=0$ and $Z\ne0$. The first case contributes at most $2\beta\Pr(Z\ne0\mid\mathcal H)$ including its own probability; the second case costs at most the same by the bound on the norm. Integrate. The probability vector augmented by its no-mark mass has TV bounded by the $\ell^1$-difference of its nonzero masses.

Fix a retained $e=(i,b,y)$. If the parent is at depth $d$, the older active $y$ has depth $d$ or $d+1$. Their two ancestors at depth $d-s_0$ are distinct, and were both known at the end of processing depth $d-s_0-1$. The distance exclusion ensures that the private paths from these ancestors to the two endpoints are disjoint. Conditional on the full fine history at that generation cut, couple just these two paths to separate ordinary $P$-walks from the known ancestors. Each selected child rank costs $O((BK+b_0)/D)$: (3) accounts for lost neighbors and at most $b_0$ earlier sibling choices are additionally forbidden. The true interleaved sampling proceeds unchanged; at each selected walk step, an ideal step of the indicated $P$ law is drawn by maximal coupling if the current labels agree and drawn from its $P$ law otherwise. Given the earlier ideal path steps and fine history, it still has that $P$ law. Since all retained step schedules are fixed by $\mathcal F$, their joint ideal law given the generation cut is that of two independent walk paths. There are at most $2s_0+1$ steps. Therefore uniformly over that fine cut the conditional expected raw rate is
$$
 p_G+O\!\left(\frac{\sqrt v+B^2K/r+B r^{-10}+1/r}{r}\right).
                                                                  \tag{9}
$$
In fact the walk endpoint expectation of $c'$ is $\mathbb E_{\pi\otimes\pi}c'+O(B r^{-10})$; replacing $\pi$ by uniform costs $O(\sqrt v)$ since $\pi\le C/n$, the row sums of $c'$ are $O(n)$, and $\sum_x|\pi(x)-1/n|\le\sqrt v$. The uniform expectation equals $D^2/n+O(v+1/r)$ by summing $\sum_x d_x(d_x-1)$. The path coupling change is bounded by $O(B^2K/r)$ in the codegree before division by $D$. This use of the variance avoids needing a fast supremum bound for $g$.

Put $h=\lceil(s_0+5)W\rceil$, and let $\mathcal H_i$ be the marks through time $i-h-1$, interpreted as empty for negative indices. Each abstract generation has at most $W$ positions (at the generation transition they are all simultaneously queued). Thus $\mathcal H_i$ is measurable at the fine generation cut for any retained candidate in batch $i$; roots of completed older components do not change this. Apply the tower property in (9) and sum over at most $K b_0 W$ candidates. The error relative to the deterministic categorical probabilities $p_G$ per position is
$$
           O\!\left(\frac{K b_0 W}{r}
               (\sqrt v+B^2K/r+B r^{-10}+1/r)\right)=o(1).   \tag{10}
$$
To replace conditioning on $\mathcal H_i$ by conditioning on **all** previous marks, take $V=(w_e)_e$ and use (8) with $Z$ the recent mark record. Each recent batch has nonzero probability at most $\beta$, so summing (8) over $i$ costs at most
$$
                      4Kh\beta^2
          \le r^{o(1)}O(B^2 K^{5/2}/r^2)=o(1).              \tag{11}
$$
This is an average over actual raw pasts, not a uniform assertion after conditioning on a rare observed earlier mark. It directly compares the full conditional path laws by telescoping their conditional kernels, or coupling sequentially while previous marks match. It does not expand the probability of seeing no other mark by a fixed-order formula.

Finally the deterministic categorical product at the retained positions differs from the ordinary independent Bernoulli product by at most $C K (b_0 W p_G)^2=o(1)$, by the per-batch probability of two or more independent successes and the corresponding singleton mass adjustment. Together with the discarded positions and (5), we have discrete endpoint TV conditional on good abstract lists, uniformly over the original host window. Integrate over $\mathcal F$, use its high probability cap, and transfer from the lift to the genuine fine history via the integer lift. This compares the **joint ordinary ER law of integer counts and all exactly positioned revealed surplus edges through $K$ batches** to that of the genuine block.

## 4. Closing the entire sample at the late empty queue

Stop at the first empty queue at a processed count in $[t_0,2t_0]$, using a common cemetery event on failure. This is a deterministic projection of the count-plus-mark record; on success every edge in all processed components is recovered, and there are no edges to the unseen positions. Success follows from tightness of the $r^{-2/3}$ largest component size for either process, or from the genuine result and the established prefix TV. The vertex positions in the actual and direct models may be assigned one uniform permutation of $[r]$ after the abstract discovery, since the original sample labelling is uniform independent of the host-labelled exploration and all its auxiliary choices.

For ordinary ER, condition on the full stopped integer and endpoint record, and also disclose the names of all processed vertices, all neighbor-query answers touching them, and their randomized order. This is an adaptive edge exploration, so the unseen induced graph at the empty stop has exactly the $G(r-\tau,p_G)$ law, independently of the record given its remaining size. Equivalently this follows by the product-law reveal rule at each incidence query, then restricting at the adapted stop. Its triangle-free veto thus depends only on a triangle in the prefix or one in this independent complement. Uniformly for $\tau\le2t_0=o(r)$,
$$
 \Pr(G(r-\tau,p_G)\text{ is triangle-free})
                       =e^{-1/6}+o(1),                       \tag{12}
$$
by fixed factorial moments of triangle counts. A triangle in a successful prefix occurs with probability $o(1)$. Here is the needed argument for this growing prefix: condition on a named planted triangle in ordinary ER. The size of its containing component is tight as $r\to\infty$, because for any fixed truncation of the exploration from three seeds the fresh neighborhoods converge to Poisson(1) branching, which becomes extinct almost surely. On a fixed size cap $A$, conditional on the full graph, the probability that the first $J$ uniform restarts in the first $K$ steps hit it is at most $AJ/(r-K)$ when counting only restart attempts up to step $K$ and up to the first $J$ restarts, since the queue is empty at a restart. Summing the planted bound over named triangles costs only the bounded expected total number, and then $A\to\infty$; probability of failure of (2) is already $o(1)$ under the unconditioned ER law. This counts the entire component meeting the prefix, not merely triangles whose sites happen to be chosen as roots. By (12) the law of the stopped record conditioned on triangle-freeness of the entire direct block is consequently TV $o(1)$ from its unconditioned law. Its conditional remaining kernel is exactly $G(r-\tau,p_G)$ conditioned triangle-free.

On the genuine side condition first on the fine cutoff history. The new surplus record is already measurable there: surplus edges between selected sites are deterministic functions of their host labels and the fixed host, and neither their incidence nor the added raw coins are needed in that law. By the late conditional full remainder input, replacing the remaining adjacency by the direct triangle-free kernel indexed by the same $r-\tau$ costs $o(1)$ on average. Marginalization keeps the same bound when only the abstract recorded prefix is retained. The prefix TV just proved, unchanged by applying a common residual kernel, now couples to the direct globally triangle-free law with its own record. Adding the common uniform $[r]$ labelling and forgetting the order gives (1).

This argument uses the genuine host's variance, spectral, codegree and complete moving forest comparison through its two linked inputs. It does not assert that an arbitrary near-regular host is sufficient, or that the calibrated parameter can be replaced by a nominal edge density. The particular mechanism that closes the growing intermediate prefix is (8): a rare mark can convey information across a private-path window only if the recent mark record is nonempty, and this charges the product of the two local mark budgets rather than dropping logarithmically many small unicyclic components.

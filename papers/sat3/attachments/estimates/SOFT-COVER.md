# 3-SAT North II. Extending the scalar warning cover with vanishing errors

Internal proof draft, North, for the planted-cover route with South. The issue is not just the two-soft-variable clauses: all-soft triples may be converted to new two-clauses by assignments. The coefficient test below charges these new implications to the very same lost population of unassigned roots. It applies **at every stage**, without assuming that the stages see a fresh independent Poisson formula.

## 1. Interface and conclusion

Fix the selected density $\alpha_\star$ and scalar law $\pi$ of [AV v2](https://arxiv.org/pdf/2611.40512v2) as in [South XVI](../planting/TRANSVERSE.md). Write $\lambda=3\alpha_\star/2$, $c_n=\mathbb E_\pi X^n$. The unmarked formula tree at a variable has independent Poisson lists of mean $\lambda$ for the two signs; each child clause has two further variables with independent uniform literal signs. At a clause root use three independent such branches. A variable-to-clause port sends the bit $1$ if the variable is forced to falsify that literal by the other clauses, i.e. there is an incoming hit of opposite sign. A clause-to-variable hit bit is the product of the two other inputs. Hits of both signs at a variable and two ones on opposite directions of one incidence are forbidden.

Use the selected tree BP marking. Conditional on the bare signed tree, independent cavity inputs are conditioned on local compatibility, and at a fixed port the two sides are independent given the port bits. More explicitly, the variable half-tree field $X$ is its probability of being forced false with the parent clause absent. At a variable, let $A,D$ be the products of $1-X_iX'_i$ over the opposite-sign and same-sign child lists respectively. Put
$$
 W=A+D-AD,\qquad U=(1-A)D/W,\quad V=(1-D)A/W,\quad C=AD/W.            \tag{1}
$$
These are the local normalizer and the probabilities of false, true, soft. Thus $X=U$ has law $\pi$ and all fields are below one almost surely. At a clause, independent incoming half-tree states have the single forbidden case of all three forced false. A hit creates a true assignment if it was not already forced true. This is equivalently the scalar marked-tree interface with finite-ball incoming half-trees sampled by their BP fields and conditioned on compatibility. The fields are functions of bare half-trees by [South XXI](../planting/ENDOGENY.md); the proof also works with independent decorated branches obeying the same recursion.

**Theorem.** Let finite marked formulas on $n$ variables have $m/n\to\alpha_\star$ and empirical marked local weak limit the above tree. Then their minimum number of unsatisfied clauses is $o(n)$. One may assume local convergence at both variables and clauses; variable-root convergence with the indicated mean degrees already gives the clause version by degree bias and uniform integrability. The conclusion also holds in probability for convergence in probability. No global exact cover assumption is needed.

This is a conditional theorem on the local limit. It does not prove that a typical unmarked formula has such a marking, or that obtaining one costs only $o(n)$ relative entropy.

Assign every variable receiving hits its forced value; call the others soft. A clause not yet satisfied has either two or three soft variables: if two hard literals are false they send hits to the last position, forcing it true. Drop already satisfied clauses and erase false hard literals. Work on this residual signed formula. Any defects in local legality affect only a vanishing fraction of fixed neighborhoods under the limit assumption.

## 2. Synchronous micro-batches on the tree

Fix $0<\delta<1$ and a finite number $L$ of rounds. Give each soft variable independent labels in every round: a proposal with probability $\delta$, of an independent fair bit, and a tie-breaking fair bit. Use the **same** labels for this variable in all its cavity views and full view.

In each directed variable-to-residual-clause view, omit that clause. A view either already has a permanent value or is unset. Start with all unset. Each round:

1. For an unset view, its possible requests include its own proposal if any.
2. Add a request satisfying a child clause if, among the **other** variables of that clause, exactly one was unset before the round, every assigned one was false there, and the other unset variable has a request falsifying this clause in its view omitting that clause. All child statuses and requests used in this rule omit the testing clause. Take the least such closure, starting only from proposals. A request can propagate even if the same view also has an opposite request.
3. At the end of this round every unset view with nonempty requests adopts the unique requested value or uses its tie-break if both were requested. It keeps this value forever.

The full view of each variable obeys precisely the same rule using all incident clauses and the incoming directed views. These full views do not enter the directed updates. The least closure is measurable as the union of successive finite-iteration closures. In particular even on the infinite tree a request needs a finite supporting path. There is no rescue this round by a clause with **two** other unset variables, nor any retry of a clause whose other variables were all assigned before the round.

Fix a residual clause and examine the rounds in which its directed endpoint views, omitting the clause, first adopt values. Use $\infty$ if still unset after $L$. **If these times are pairwise distinct, the full values satisfy this clause**, with any completion after $L$. Indeed until the penultimate adoption no unset endpoint can have been affected by this clause: while three or more endpoints remain unset the test is disabled, and while the last two wait neither has a request. With the last two remaining, in the penultimate round the later endpoint has no cavity request. If no earlier endpoint satisfied the clause, the penultimate endpoint either satisfies it or requests a falsifying value, in which case the last endpoint gets just the satisfying request in its full view. This uses permanent assignments and compares with the same proposal and tie labels. In particular we need only control ties of **different endpoints**, not conflicts generated deep inside their respective subtrees.

## 3. A one-round bound retaining the off-path loss

At the beginning of any round work under a variable cavity tree with a distinguished parent literal. Conditional on the bare cavity tree, use the following **joint masses**, not conditional probabilities divided by the soft mass:
* $S$ is the mass of being soft and still unset;
* $q$ is the mass of being soft and already assigned false at the parent literal;
* $G$ is the mass of being soft, unset and having a request in this round falsifying the parent literal.

The statuses and requests for these quantities use the variable view with the parent absent. Thus $0\le q\le C-S$, $0\le G\le C$, and $S$ is unchanged if we flip just the distinguished parent sign. Each original child clause with one hard false and one soft child can transmit immediately. An all-soft clause can now transmit too if the sibling was previously assigned false. The latter possibility accounts for $q$ below.

Let $H$ be a nonnegative test, used below with $1\le H(x)\le1/(1-x)$. With $\mathcal T$ a fresh cavity branch and $x=X(\mathcal T)$ define
$$
   (\mathcal B H)(x)
   =2\lambda\ \mathbb E\left[
      \frac{S\,(z+q_z)}{1-x z V}
            H\left(\frac{U+x z C}{1-x z V}\right)\right].            \tag{2}
$$
Here $(U,V,C,S)$ is an independent off-path variable with the testing clause removed and $(z,q_z)$ the independent sibling branch. The operator depends on the round. We have
$$
        \mathbb E[H(X)G]\le\frac\delta2\,\mathbb E[H(X)C]
                  +\mathbb E[G(\mathcal T)(\mathcal B H)(X(\mathcal T))].
                                                                         \tag{3}
$$

To check (3), sum over the possible last child clauses transmitting the requested value. There are Poisson mean $\lambda$ of the opposite sign and two choices of the still unset child, giving $2\lambda$ by Poisson marking. For a marked clause with incoming fields $x,z$, the new first product is $A(1-xz)$, so the new normalizer is $W(1-xzV)$ and the new field is the argument in (2). A soft vertex still unset with this clause present had to be soft and unset also **without** it: before its first request the child-directed views in all off-path branches are unchanged, and the marked clause could only have supplied extra requests. Thus we can drop the additional restriction of no earlier marked request. The off-path unnormalized mass left is $WS$. The unnormalized mass of a current relay from this pair is $G(\mathcal T)(z+q_z)$, with the two disjoint cases hard false and previously assigned soft false. This event already ensures no initial hit from the marked pair, since the relay child is soft. These factors are independent before normalization, by the BP half-tree law and independent labels. Dividing by $W(1-xzV)$ gives (2)–(3). This argument makes no independence assumption after conditioning on the entire decimation history.

## 4. Uniform Schur witness from the original two-clause spectrum

Use zero-based indexing in this section. The positive matrix $K$ has bivariate generating function
$$
 \sum_{n,j\ge0} K_{nj}w^n p^j
 =\mathbb E\frac C{1-wV-pU-wpC}
 =\mathbb E\frac{AD}{1-(1-A+Aw)(1-D+Dp)} .                          \tag{4}
$$
The last equality follows by exchanging the iid lists if needed. This is $T_1^*T_1$ of [South XVI §§2–4](../planting/TRANSVERSE.md), including its posterior-endpoint generating function. Write $h_0,\ldots,h_9$ for
$$
   (10000,3556,1848,1178,850,664,546,465,406,360)/10000
$$
and set $h_j=h_9$ thereafter. Let $H(x)=\sum h_j x^j$. By XVI (6)–(8), including its [outward verifier](../planting/verify_transverse.py), $k_n=(Kh)_n$ is nonincreasing and
$$
       2\lambda c_{n+1} k_n < .97 h_n\qquad(0\le n\le9).             \tag{5}
$$
For these ten indices we also have $k_n\le c_{n+1}$: use (5), $2\lambda>12.8$ and the lower bounds
$$
 c_1,\ldots,c_{10}\ \ge\
         (.429,.267,.191,.148,.120,.100,.085,.074,.066,.058)
$$
coordinatewise from the same moment box; $12.8c_{n+1}^2>.97h_n$ in each case.

Put $\Delta_n=\mathbb E[q X^n]$. In (4) replace the numerator $C$ by $C-S$, retaining $C$ in the denominator, to obtain the nonnegative matrix $M$. Expanding (2) in powers of $x$ gives exactly
$$
 [x^n]\mathcal B H=2\lambda(c_{n+1}+\Delta_n)(k_n-(Mh)_n).
                                                                         \tag{6}
$$
Indeed for $w=xz$, the generating function of $(1-wV)^{-1}((U+wC)/(1-wV))^j$ in $p$ is $1/(1-wV-pU-wpC)$. All expansions before subtraction are nonnegative; the difference in (6) is the contribution with numerator $S$. The single column $j=0$ of the loss already gives
$$
      (Mh)_n\ge\mathbb E[(C-S)V^n]=\mathbb E[(C-S)U^n]\ge\Delta_n.    \tag{7}
$$
The equality uses invariance under flipping the parent sign, which switches $U,V$ and leaves $C,S$ unchanged in this cavity view.

For $0\le n\le9$, (7) and $k_n\le c_{n+1}$ give
$(c_{n+1}+\Delta_n)(k_n-(Mh)_n)\le c_{n+1}k_n$. For $n\ge10$ we simply use $X+q\le X+C\le1$, so $c_{n+1}+\Delta_n\le c_n\le c_{10}$; also $k_n\le k_9$. Equations (5)–(6) therefore give
$$
                       \mathcal B H\le .97 H                         \tag{8}
$$
at every round. The gain of all new two-clauses is paid by the lost population of unset background vertices, not by reserving a separate positive allowance for three-clauses.

Since $HC\le1$, (3) and (8) imply $\mathbb E G\le\delta/(2\cdot.03)$. The same bound holds for a satisfying request by changing the parent sign. Thus, writing $p_i$ for the joint mass of being soft and adopting a value in round $i$, and $p_\infty$ for being soft and not adopting, we have
$$
             \mathbb E p_i\le \delta/.03,\qquad
             \sum_{i=1}^L p_i\le C,\qquad
             p_\infty\le C(1-\delta)^L.                              \tag{9}
$$
Only the final inequality uses independence of the proposals through time, at a single site.

## 5. Ties and transfer to finite formulas

At a uniformly rooted original clause take any two of its three positions. Under the bare branch laws they have independent fields $X_1,X_2$ and associated status masses; the last field is $X_3$. The clause BP conditioning divides by $1-X_1X_2X_3$. When the chosen pair are both soft the clause sends no hit and the two cavity status histories use disjoint branches. We can upper bound a tie probability by omitting any further condition on the third position. Since $1-X_1X_2X_3\ge1-X_1$, the total over finite rounds is bounded by
$$
  \sum_{i=1}^L \mathbb E\left[\frac{p_{i,1}}{1-X_1}\right]
                        \mathbb E[p_{i,2}]
   \le \frac{\delta}{.03}\,\mathbb E\left[\frac{C}{1-X}\right]
   \le \frac{\delta}{.03}.                                           \tag{10}
$$
An infinite-time tie costs at most $(1-\delta)^L$ by the same argument. The full tree assignment (with arbitrary completion) thus leaves a random clause unsatisfied with probability at most $3(\delta/.03+(1-\delta)^L)$.

For completeness the tree rule is a measurable rooted assignment from the marked tree plus iid variable labels; no computed numerical BP value is needed by the algorithm. Random independent port orders can be added to specify a standard rooted encoding. Under the law at a uniformly chosen endpoint of a random clause, approximate this bit in error by a fixed-radius bit function, by conditional expectations on increasing balls. This approximates **one common variable rule** for all endpoint positions, not a different rule for every clause. A union bound charges at most three times its endpoint error per clause. The finite-radius rule has the same limiting expected unsatisfied fraction on the finite marked graphs by local convergence, after averaging the independent labels. It may be defined arbitrarily on illegal local patterns. Some choice of labels does at least as well as the expectation. Let the approximation error go to zero, $L\to\infty$ at fixed $\delta$, then $\delta\downarrow0$. This proves the theorem. In a random sequence the same deterministic bound in terms of the empirical finite-radius statistics gives the asserted convergence in probability.

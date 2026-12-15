# Factorial moments of singleton marks under the planted law

This supplies finite bounds for the two moments used in [Singleton changes](SINGLETON.md). We count marked **positions**. The alphabet can have an arbitrary finite size.

Suppose an event for $d$ iid draws forces every site of a specified set $S$ of size $s$ to carry a letter of probability at least $t$, appearing nowhere else. For $st\le1$,
$$
 \Pr(\text{event})\le(1-st)^{d-s}.
$$
Fixing the letters on $S$, only distinct choices can contribute. Every remaining site avoids the chosen letters, whose total probability is at least $st$. The weights of all choices on $S$ sum to one. [Sites](../../../lean/lean-4.34.1/Response/Regular/Sites.lean) proves this bound by grouping the finite product law according to its restriction to $S$.

Each singleton mark forces its site to have the preceding property. Thus for a distribution dominated by the iid mass divided by $Z>0$, the first and second factorial moments of the count are at most
$$
 d(1-t)^{d-1}/Z,\qquad d^2(1-2t)^{d-2}/Z.
$$
The second bound sums over unequal ordered pairs and enlarges their number to $d^2$. See [SiteMoments](../../../lean/lean-4.34.1/Response/Regular/SiteMoments.lean).

Now take an alphabet of $k$ hard colours of equal mass $p$ plus a wildcard. Write $Z$ for the validity probability and assume $3p\le1$. Soft centres contribute zero changed positions. On the slice with hard centre $c$, every draw avoids $c$, and each changed site carries a hard singleton. The iid law conditioned to avoid $c$ gives each other hard colour mass $u=p/(1-p)$. The original star mass on this slice is at most $(1-p)^d/Z$ times this iid law. Summing over $c$ gives the bounds in [HardMoments](../../../lean/lean-4.34.1/Response/Regular/HardMoments.lean):
$$
 M=\frac{k(1-p)^d}{Z}d(1-u)^{d-1},
 \qquad
 N=\frac{k(1-p)^d}{Z}d^2(1-2u)^{d-2}.
$$
The proof uses only domination, avoidance and the singleton implications. In particular it does not require a separate lower bound on the probability of seeing all alternatives after conditioning on a hard centre. In the critical window the prefactor is bounded and $(1-u)^{d-1}=O(m^{-2})$, $(1-2u)^{d-2}=O(m^{-4})$. This yields the scales used in (5), once the asymptotic parameter estimates and the identification of the planted law have been made.
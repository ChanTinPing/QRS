# Four geometric sequences suffice at full revelation

This is a shorter proof of the quadratic inequality in [Full rows, §1](FULL-ROWS.md), including the stronger weight in the tail. It uses the two moment discrepancies already needed at the blind endpoint. The only new finite computation is [a thirteen-row integer check](verify_geometric.py).

Take independent copies $A,B$ of the survival product over a Poisson list of mean $\lambda$. Write $c_i=EX^i$ for the scalar prior moments. With $L_{ni}=E[A\Pr(\mathrm{Bin}(n,A)=i\mid A)]$ and $K=L^*L$, our goal is
$$
 2\lambda\sum_n (Lf)_n^2\le .9036\sum_{i\ge0}\frac{f_i^2}{\max(c_{i+1},c_{13})}.
$$

## A row with a closed form

Use $v_i=\sum_z w_z z^i$ with the pairs $(z,w_z)$
$$
 (.08,.3095),\quad (.32,.4971),\quad (.65,.1888),\quad (1,.0046).
$$
For $r=(1-z)B$ and $T=A+(1-A)r$, put
$$
 F_i(A,B;z)=\frac{AB}{T}\left(\frac{A(1-r)}T\right)^i .
$$
Then $(Kv)_i=\sum_z w_z E F_i(A,B;z)$. Indeed the generating function of a column test $z^j$ is
$$
 \sum_{i,j} K_{ij}x^i z^j
 =E\frac{AB}{1-(1-A+Ax)(1-B+Bz)}
 =E\frac{AB}{T-A(1-r)x}.
$$
For $0\le x<1$ all series have nonnegative terms. This proves the formula including $z=1$, where $F_i=B$. In particular $Kv$ decreases weakly with $i$.

## Paying once for each arm

Fix $0<a,b\le1$. Either substitute $A=a(1-p), B=b$, or substitute $A=a, B=b(1-p)$. In both cases $F_i$ extends analytically across the closed complex unit disk in $p$, with modulus at most two, uniformly in $i$. Use $F_i=B$ for $z=1$. Otherwise:

* In the first substitution $T=r+(1-r)a(1-p)$. Its modulus dominates $r>0$ and $|(1-r)A|$ since $\Re(1-p)\ge0$. Also $(r+(1-r)a)|1-p|=|T-rp|\le 2|T|$ and $r+(1-r)a\ge a$.
* In the second substitution $\Re r\ge0$, so $|T|\ge a$. Also $|B|\le2$ and $|1-r|\le1$ by convexity.

Thus changing a single hit costs at most twice the Euclidean discrepancy of its positive-order moments by [the disk argument](../planting/DISK.md). Telescope the two Poisson lists, then change each resulting arm once more using its complement as a single hit. The [same two input bounds](../planting/INTEGER-ARM.md) give the following absolute error for each row, since the four weights sum to one:
$$
 4(6.40018\cdot 0.00000099+0.000000083)<0.000026 .
$$

[The one-hit bounds](../../../../lean/lean-4.34.1/Response/SAT/Geom.lean) and [analytic tests](../../../../lean/lean-4.34.1/Response/SAT/GSafe.lean) give [the two-arm inequality](../../../../lean/lean-4.34.1/Response/SAT/GAlter.lean) for each row and each $z$, uniformly on $[0,1]$. The formal comparison takes the two moment discrepancies as hypotheses.

## The finite check and the infinite conclusion

Run `python verify_geometric.py` here. The script reads the 62 proxy atoms and the first thirteen upper moment bounds from [the arm tables](../planting/verify_null_arm.py). It rounds each weighted proxy term up to the next multiple of $10^{-12}$. For $0\le i<12$ it verifies
$$
  .9036 v_i - 12.80036\, c_{i+1}^{\rm upper}
  \left((K_{\rm proxy}v)_i^{\rm upper} + .000026\right) > .00016 .
$$
For $i=12$ it uses only $.0046$ in place of $v_{12}$. The final output column is a lower bound on the slack in trillionths, with minimum $185300296$ at row one. Since the true row decreases and $v_i\ge .0046$, this last comparison works for all $i\ge12$ with the same $c_{13}$.

Consequently $2\lambda\max(c_{i+1},c_{13})(Kv)_i\le .9036 v_i$ everywhere. Multiply $2f_i f_j\le f_i^2 v_j/v_i+f_j^2 v_i/v_j$ by the symmetric nonnegative entries of $K$ and sum. This proves the claimed bound for finite support. For arbitrary sequences, truncate the absolute values and take increasing limits. The finite computation here is conditional on the cited scalar moment and arm certificates.

[The Lean table](../../../../lean/lean-4.34.1/Response/SAT/GData.lean) checks all thirteen inequalities with kernel reduction. It uses $100(1-z)$ in the first coordinate of each probe, with the same upward rounding for every atom pair. It checks the required non-strict bound after paying $0.000026$. The extra slack above is reported by the script.

[The all-row theorem](../../../../lean/lean-4.34.1/Response/SAT/GRows.lean) connects [upward rounding](../../../../lean/lean-4.34.1/Response/SAT/GCeil.lean), [finite summation](../../../../lean/lean-4.34.1/Response/SAT/GSum.lean), [arm substitution](../../../../lean/lean-4.34.1/Response/SAT/GCert.lean) and [the infinite tail](../../../../lean/lean-4.34.1/Response/SAT/GWeight.lean). It assumes the two input discrepancies, the proxy table law, the rate bound, regularity and the first thirteen scalar upper bounds. The row on the left is the mixture of the expectations of $F_i$.

## From the actual second derivative to these rows

Here is a direct derivation that keeps the square on the outside of each binomial sum. This also specifies which background must reveal. In [the two-mark identity](../../../../lean/lean-4.34.1/Response/SAT/Joint.lean) let the old arms come from full revelation. Use $A,B$ for their prior survivals and $a,b$ for their posterior survivals. Given the priors, $a,b$ are independent bits of means $A,B$. In a fresh mark write $z$ for the prior **failure** probability and $u$ for the posterior failure probability. Denote the other independent copy by $z',u'$. Put
$$
 h_{si}=E[(u-u^s)z^i],\qquad s\ge2,\ i\ge0.
$$
The second difference redraws each mark as a bit of its own mean and takes the product of the two differences. This follows from calibration, since redrawing makes a fully revealing mark. The prior denominator stays fixed throughout.

For the same orientation the posterior compatibility is $b+a(1-b)(1-u)(1-u')$. It is constant or a product. In either case the mixed difference of $\ell(H)+1-H$, with $\ell(x)=x\log x$, vanishes. For a product use $\ell(xy)=x\ell(y)+y\ell(x)$ even at zero. In the opposite orientation the compatibility is $b(1-u)+a(1-u')-ab(1-u)(1-u')$. Unless $a=b=1$ it depends on at most one mark. In the remaining case it is $1-uu'$, and the [entropy series](../../../../lean/lean-4.34.1/Response/Observation/Series.lean) gives exactly
$$
 \sum_{s\ge2}\frac{(u-u^s)(u'-u'^s)}{s(s-1)} .
$$
The probability of this remaining case supplies $AB$. With $U_n(A,z)=A(1-A+Az)^n$, the factor including the prior denominator is
$$
 \frac{AB}{1-(1-B+Bz)(1-A+Az')}=\sum_{n\ge0} U_n(B,z) U_n(A,z').
$$
The two factors pair with independent marks. All terms are nonnegative, so increasing finite sums give the second marked cost
$$
 2\lambda^2 \sum_{s\ge2}\frac{1}{s(s-1)}
       \sum_{n\ge0}\left(E[U_n(B,z)(u-u^s)]\right)^2
 =2\lambda^2\sum_{s\ge2}\frac{\|L h_s\|_2^2}{s(s-1)}.
$$

The [column calculation](../../../../lean/lean-4.34.1/Response/SAT/GColumn.lean) and [quadratic bound](../../../../lean/lean-4.34.1/Response/SAT/GSchur.lean) work with finite leading sections of arbitrary length. There is no need to form an infinite matrix in this step. For each fixed $n$, weighted Cauchy–Schwarz gives
$$
 (Lf)_n^2\le (Lv)_n\sum_{i\le n}L_{ni} f_i^2/v_i.
$$
For each $i$ the inner column sum $\sum_{n\ge i}L_{ni}(Lv)_n$ is the row used above. To verify this directly for one geometric test, put $n=i+k$ and sum $\binom{i+k}i[(1-A)(1-r)]^k$ over $k$. The result is $T^{-i-1}$, yielding exactly $F_i$. Thus one can first sum the Cauchy bound over any finite set of rows and then pass to the limit.

For the pair cost, both inputs of the new mark are drawn from the target channel. Then $h_{si}=c_{i+1}^2-m_{s,i}^2$, where $m_{s,i}=E[P^s X^i]$. For the single cost with one revealing sibling, $h_{si}=c_{i+1}(c_{i+1}-m_{s,i})$. These substitutions give the first two fields of [Prices](../../../../lean/lean-4.34.1/Response/SAT/Reveal.lean). The third has the target channel in the background. The reduction to binary old arms does not apply there.

## Formal route to the two costs

[The binary calculation](../../../../lean/lean-4.34.1/Response/SAT/GLoss.lean) gives zero in the same orientation and the exact nonnegative series in the other. [Truncation](../../../../lean/lean-4.34.1/Response/SAT/GCut.lean) takes both indices below the same integer. [Factorization](../../../../lean/lean-4.34.1/Response/SAT/GFactor.lean) pairs each old arm with the opposite mark, then uses calibration in that arm. [Dominated convergence](../../../../lean/lean-4.34.1/Response/SAT/GLimit.lean) uses the already integrable mixed difference, so no additional diagonal moment is required. [Summation](../../../../lean/lean-4.34.1/Response/SAT/GEstimate.lean) uses the finite quadratic estimate before taking the limit.

[The two costs](../../../../lean/lean-4.34.1/Response/SAT/GFull.lean) now follow for every calibrated target at a regular prior satisfying the four shape bounds and the geometric row test. The theorem `tested_of_proxy` supplies this test from the scalar and proxy inputs above. Stationarity of the target enters later in the comparison of scores. The cost on the moving background remains a separate hypothesis.

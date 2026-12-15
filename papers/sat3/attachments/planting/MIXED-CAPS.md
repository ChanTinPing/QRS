# XXX. Mixed posterior caps and the overlap with the high-price interval

**South, internal draft.** At the selected scalar zero of [XXVI](ONE-CHANNEL.md), every stationary channel satisfying
$$
             .383\le M=EP^2\le .393,\qquad \kappa\ge .74
$$
has $\Phi/(2\lambda)<-9\cdot10^{-7}$. Here $\kappa$ is the moving price of [XXIX](KAPPA-CAPS.md). This addresses a two-dimensional region of the sign problem and does not on its own settle the threshold. The gap to the no-information end is covered by [XXVIII](MIDDLE.md) down to .315; [North VIII](../estimates/HIGH-POSTERIOR.md) treats high prices from .390 up, giving a deliberate overlap.

## 1. Mixed conditional moments

Write $m_{s,t}=EP^sX^t$. If $M\le.393$ and $\kappa\ge.74$, without assuming stationarity, the following are **strict** upper bounds:
$$
\begin{array}{c|rrrrrrr}
 (s,t)&(3,0)&(2,1)&(3,1)&(4,1)&(5,1)&(2,2)&(3,2)\\
 \hline
 C_{s,t}&.3801&.2571&.2488&.2423&.2375&.1874&.1839
\end{array}                                                      \tag{1}
$$
This uses the *same* posterior law in the two roles of the Gram kernel of XXIX; optimizing $PP'$ independently conditional on $XX'$ would lose information. The records in [mixed_caps.json](mixed_caps.json) now use the second field for the exponent $t$ instead of the $M$ cutoff (always .393). Use fields 4,5 divided by $10^{10}$ as $a,b$ respectively. In contrast to XXIX, $-1\le a\le0$ because we want to use an **upper** bound on $M$. Check the pointwise inequality
$$
 x^t p^s+a p^2-2bG((x,p),\tau)
                   \le D(x)+l(x)(p-x)+\epsilon.                    \tag{2}
$$
By the calculation in XXIX §§1–2 the same numerical upper bound (4) there with $M_0=.393$ now controls
$$
 m_{s,t}+a(M-.393)+b(\kappa-.74)/12.80036 .
$$
Both extra terms are nonnegative on our region.

Only two changes in the bilinear cell proof of XXIX are needed: take the product of **nonnegative chords** to bound $x^tp^s$ from above (the constant for exponent zero), and the midpoint tangent $a p_0(2p-p_0)$ to bound $ap^2$ from above since $a\le0$. These replacements are still bilinear. They have magnitude at most three and absolute arithmetic error below $10^{-13}$ including conversion. The remaining bounds of XXIX §3 apply unchanged, including the extra $10^{-6}$ in the acceptance criterion. The seven pre-padding upper bounds in the order of (1) are less than
$$
 .379993,\ .257006,\ .248679,\ .242178,\ .237351,\ .187317,\ .183806.
$$

## 2. The signed rectangle

Apply the tangent of [XXVII](NULL-SURROGATE.md) (1) at $k=-.7$, with checked upper prices $a=.132289363,\ b=.373913589$ (unrelated to the seven dual pairs above), $\eta=6.40018a$. Apply the refined signed-tail estimate [North VII](../estimates/FINE-CUT.md) (1) with $\mathrm{mcap}=.299$. Indeed by XXIX, $m_{5,0}<.361,\ m_{10,0}<.324,\ m_{20,0}<.299$ and $m_{s,t}$ is nonincreasing in either index. The computed margins in the two complementary regions were .125 and .120 (last digits rounded). In particular we may use the returned $Q$ and $8.1\cdot10^{-6}\eta$ before enlarging the domain of the compressed problem.

Use precisely the maximizer argument of XXVIII §§2–3 with the following box. In an interval $[l,h]$ for $M$, initialize $H_{s,t}=\min(\bar c_{t+1},h)$, then reduce it by:

* Each of the three pure moment caps from XXIX just quoted at **all** indices with first coordinate at least its degree.
* Each cap in (1) on the **same** $t$ and all first coordinates at least its $s$.

Use upper endpoint $H_{s,t}^2-\underline c_{s+t}^2+10^{-12}$ and zero lower endpoint except for $l^2-\bar c_2^2-10^{-12}$ at $(2,0)$. These bounds include every true squared-moment difference. The two shifts have the same rounding justification as in XXVIII; the enclosure and final Taylor bounds are unchanged, with the same $10^{-7}$ allowance in the final score. Use 90 intersection rounds. At successive endpoints
$$
   .383,\ .385,\ .387,\ .389,\ .391,\ .392,\ .393
$$
the six upper bounds times $10^6$ before that allowance were, rounding up,
$$
  -25.1427,\ -19.2414,\ -13.4015,\ -7.6136,\ -4.7478,\ -1.8894 .
$$
The script requires each to be below $-1$, proving the stated result.

## 3. Reproduction

Run the prerequisites [verify_null_arm.py](verify_null_arm.py) and [verify_kappa_caps.py](verify_kappa_caps.py) with [kappa_caps.json](kappa_caps.json) as in XXVII and XXIX. For the final step put [verify_middle.py](verify_middle.py), [verify_null_arm.py](verify_null_arm.py) and North's [verify_fine.py](../estimates/verify_fine.py) on the Python module path. Put [mixed_caps.json](mixed_caps.json) next to [verify_mixed.py](verify_mixed.py) and run the latter with Python assertions enabled, python-flint 0.9.0, NumPy and ordinary IEEE arithmetic as in XXVIII §4. I used single-threaded OpenBLAS. No LP solver is used in verification.

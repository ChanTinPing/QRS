# Low overlap reduces to irregular wildcard sources

Use the notation of [the pointwise criterion](POINTWISE.md). Call a row regular if throughout the linear interpolation, every required hard marginal is at least $b=(1-10^{-6})/k$ and every required joint hard cell is at most $h=10^{-9}/k$. This definition includes both endpoint tests. Let $d$ denote the number of slots, written as $n+1$ in Lean.

## Paying for the regular estimates

Set $x=\exp(\log(k)/100)$, $\rho=x^2/k$, and take the selection cutoff $127$ and the tail parameters $64,\sqrt k$. For fixed positive tilt and fixed degree window, eventually
$$
  1+2Me\le x,\quad
  1.999k\log k\le d\le kx,\quad
  160\,\mathrm{softCut}(k)/t\le x/k .
$$
Here $M$ denotes the slot discount factor. Substitution gives
$$
  2Me\,\exp[-d(b-127h/4)]\le \rho/k,\qquad
  k\sqrt k(1+2Me)^2\exp(-db)\le 1 .
$$
The full marked coefficient $256e^2d^2\,10000(1+127)N$ is at most $x^4$ by the subset mass bound $e^2$ in the norm factor $N$. The large-selection contribution, including the $256k^s$ normalization with $s\in\{0,2,4\}$ twice the number of wildcard coordinates, is at most $k^{-2}W_a^2$. Indeed its denominator is $k^{32}$ while even $d\le k^2$ allows a numerator bounded by a constant times $k^{11}W_a^2$.

For the bounded selections $k^s\rho^s\le x^8$. The [hard refinement](HARD-ENERGY.md) gains a factor $\rho$ in place of the unweighted $V_a^2$ term. The two substitutions are checked separately in **hard_price_small** and **soft_price_small**. With $z=k^{-1/2}$ and any $A\ge1$ this proves
$$
 \log G_a(1)-G'_a(0)
 \le Ak^{1/4}\big[(\mathrm{softRow}(a)+z^2)V_a^2+z^2 V_aW_a+z^4 W_a^2\big].
$$

## Surviving case

Take $0<\eta\le10^{-13}$, $0<t\le1/2$ and $A\ge20000000$. A hard pair with error at most $10^{-20}/k$ is [regular](HARD-INPUT.md). Any other hard pair has the [large-error bound](LARGE-HARD.md). Each bound is sufficient on its own because all terms in (Q) are nonnegative. The same argument applies to a regular wildcard source.

Thus [uniform_exceptional](../../../lean/lean-4.34.1/Response/Regular/ExceptionalCriterion.lean) requires (Q) only for a supported wildcard source with a witness of failed regularity somewhere on the segment. It retains the global coupling, port symmetry, overlap cutoff and entropy feasibility hypotheses. The bound at those exceptional sources and the application to the random graph remain separate obligations.
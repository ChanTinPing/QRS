# Local Gaussian limit at a moving type

Write $p$ for the planted law of one or two complete words and $H$ for its port law. The alphabet $X$ contains only valid words. Put $P$ for the linear projection counting all directed slots of a star and dividing by $d$. Take reversible integer types $t$ of total $N$, with $Nd=2m$, and assume
$$
\sqrt N(t/N-p)\longrightarrow u.
$$
Write $S$ for the occupied non-self port orbits, $r=|X|-1-|S|$ and $H_b$ for the probability of one orientation of orbit $b$. With $R$ equal to the single-star rate for one replica and twice that rate for two, [Pivot.gaussian_point](../../../lean/lean-4.34.1/Response/Regular/PivotGaussian.lean) proves
$$
N^{r/2}e^{-NR}C(t)\ \longrightarrow\
\frac{\sqrt{2\pi}}{\prod_x\sqrt{2\pi p_x}}\prod_{b\in S}\sqrt{2\pi d H_b}
\;\exp\!\left[-\frac12\sum_x\frac{u_x^2}{p_x}
+\frac d4\sum_{a:H_a>0}\frac{(Pu)_a^2}{H_a}\right].
$$
Here $C(t)$ is the exact coefficient from [the finite calculation](FACTORIAL-TYPES.md). The hypotheses on the reference distribution are verified in [PivotReference](../../../lean/lean-4.34.1/Response/Regular/PivotReference.lean) and [PivotLone](../../../lean/lean-4.34.1/Response/Regular/PivotLone.lean). Empty port entries have zero projection along every fluctuation.

The proof first derives the port displacements by finite summation. The planted law has strictly positive mass at every valid word, so a zero projected mass excludes that port in every sample. Reversibility lets us charge the two endpoint log weights equally. On subtracting $NR$ from the exact entropy exponent this leaves
$$
-ND(t/N\Vert p)+(Nd/2)D(P(t/N)\Vert H).
$$
For $K(x,y)=x\log(x/y)-x+y$ on the positive half-line, the functions $2xK(x,y)-(x-y)^2$ and $(x-y)^2-2yK(x,y)$ have derivatives $4K(x,y)$ and $2K(y,x)$. Comparing at $x=y$ bounds $K$ between $(x-y)^2/(2\max(x,y))$ and $(x-y)^2/(2\min(x,y))$. This gives the quadratic limit directly by squeezing. The self-orbit count diverges by positive limiting frequency. All support and frequency requirements of [the Stirling calculation](STIRLING.md) thus follow.

The theorem is pointwise along arbitrary convergent displacements, including varying translates of the lattice. Summing over the lattice and computing conditioned cycle moments remain separate steps.
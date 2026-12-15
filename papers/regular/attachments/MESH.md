# Summing the central star types

[Mesh.Model.local_limit](../../../lean/lean-4.34.1/Response/Regular/MeshModel.lean) works in the models of [the exact count](FACTORIAL-TYPES.md). It retains **one local analytic hypothesis**, strict negativity of the quadratic form on the free directions. This is the stability test in [Warning I, §3](WARNING-REDUCTION.md). The argument below proves the summation implication in Lean.

Use the notation of [the pointwise Gaussian formula](GAUSSIAN-POINT.md), and write $B$ for any integral coordinates as in [the lattice calculation](PIVOT.md). The single and double models have such coordinates at $k\ge3$, $d\ge 2k+1$. The colour labels in the imbalance map are the actual occupied non-self orbits with one orientation selected. Total and imbalance are the constrained coordinates. Write $T$ for the real linear map taking a free coordinate vector to the star displacement with zero constrained coordinates. Put
$$
Q(v)=-\frac12\sum_x v_x^2/p_x+\frac d4\sum_{a:H_a>0}(Pv)_a^2/H_a .
$$
Here $P$ takes the uniform slot projection. Assume $Q(Ty)<0$ for every $y\ne0$. Let $\eta_N\to0$, $\sqrt N\,\eta_N\to\infty$ and take $Nd=2m$. Then
$$
e^{-NR}\sum_{t} C(t)\longrightarrow
\frac{\sqrt{2\pi}}{\prod_x\sqrt{2\pi p_x}}\prod_{b\in S}\sqrt{2\pi d H_b}
\int_{\mathbb R^r} e^{Q(Ty)}\,dy ,
$$
summing over the integer nonnegative star counts of total $N$, with symmetric port counts and $|t_x/N-p_x|\le\eta_N$ for every $x$. This is a joint-type neighbourhood in the double model. Additional restrictions outside this neighbourhood require their own estimates.

## The translated mesh

[The integral coordinate change](../../../lean/lean-4.34.1/Response/Regular/MeshChart.lean) has a real linear extension and inverse. In the constrained coordinates, $p$ has total one and zero imbalance. Thus for an integer free vector $j$, the reconstructed signed count has displacement
$$
(t-Np)/\sqrt N=T(j/\sqrt N-\sqrt N\,b)
$$
where $b$ is the free projection of $p$. [Reconstruction](../../../lean/lean-4.34.1/Response/Regular/MeshTypes.lean) is bijective on admissible counts. For a convergent sequence of translated mesh points, every reconstructed coordinate is eventually positive because $p_x>0$. The growing scaled window contains all these sequences. Hence [the pointwise limit](GAUSSIAN-POINT.md) applies, including arbitrary translates.

## Uniform domination

[Compactness of the unit sphere](../../../lean/lean-4.34.1/Response/Regular/MeshStable.lean) and homogeneity give $c>0$ with
$$
Q(Ty)\le-c\left(\tfrac12\sum_x (Ty)_x^2/p_x+\sum_i y_i^2\right).
$$
Choose $0<\rho<1$ with $2\rho\le c$. Eventually the window imposes relative error at most $\rho$ on every star entry, hence on the port table by its nonnegative linear formula. [The cost bounds](../../../lean/lean-4.34.1/Response/Regular/PivotSandwich.lean) give the lower quadratic approximation divided by $1+\rho$ and the upper one divided by $1-\rho$. Using these with the respective signs shows that the shifted exponent is at most $-c\sum_i y_i^2$ by [the penalty estimate](../../../lean/lean-4.34.1/Response/Regular/PivotPenalty.lean). [The prefactor](../../../lean/lean-4.34.1/Response/Regular/MeshUniform.lean) is uniformly bounded because it converges along the filter of all points in these windows. This yields a summable Gaussian bound after scaling by the cell volume.

## Riemann sums without a centre restriction

[Mesh.riemann](../../../lean/lean-4.34.1/Response/Regular/MeshRiemann.lean) extends the mesh values as constants on translated half-open product cells of side $w=N^{-1/2}$ and zero elsewhere. The exact integral is $w^r$ times the mesh sum. The cell corner $y$ converges to the argument $x$ coordinatewise as $w\to0$, with no bound on the translation needed. For $w\le1$, $\sum x_i^2\le2\sum y_i^2+2r$, so the step functions are dominated by an integrable multiple of $\exp(-c\sum x_i^2/2)$. Dominated convergence finishes the proof. [Mesh.Chart.sum_limit](../../../lean/lean-4.34.1/Response/Regular/MeshLimit.lean) combines the hypotheses and the estimates.

This calculation does not yet verify strict negativity for the warning transition, evaluate the integral by the model determinant or control the tilted cycle moments.
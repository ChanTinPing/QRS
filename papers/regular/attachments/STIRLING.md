# Sharp coefficient before summing the lattice

[Pivot.leading](../../../lean/lean-4.34.1/Response/Regular/PivotLeading.lean) evaluates the prefactor in [the exact count](FACTORIAL-TYPES.md). It applies to arbitrary sequences in a fixed support, with no speed assumption on convergence to the limiting positive frequencies.

Let $X$ be the complete star alphabet and $N=\sum_x t_x$. Write $2m=Nd$ for the number of sockets, $c$ for the induced symmetric port counts, $u$ for the orbit counts, and $z$ for the only possibly occupied self state. Let $S$ contain the occupied non-self orbits. All other orbits have count zero. Suppose
$$
t_x/N\to p_x>0,\qquad
u_b/N\to q_b>0\quad (b\in S),\qquad u_{[z]}\to\infty .
$$
Here $q_b$ is a count per **vertex**. At the planted input it is $d$ times the probability of one orientation of orbit $b$.

Set $r=|X|-1-|S|$ and $A(M,y)=M\log M-\sum_i y_i\log y_i$, using $0\log0=0$. The exact expected count $C(t)$ of compatible words satisfies
$$
N^{r/2} C(t)\exp[-A(N,t)+A(2m,c)/2]\ \longrightarrow\
\frac{\sqrt{2\pi}}{\prod_x\sqrt{2\pi p_x}}\prod_{b\in S}\sqrt{2\pi q_b}.
$$

For the proof put $F(j)=j!\exp(j-j\log j)$, including $F(0)=1$, and $G(M,y)=F(M)/\prod_i F(y_i)$. A multinomial coefficient is exactly $G(M,y)e^{A(M,y)}$. Since $s_{[a]}c_a=2u_{[a]}$ for orbit size $s$, we have
$$
A(2m,c)=2A(m,u)+2\sum_b u_b\log s_b .
$$
This absorbs the orientation multiplicities. [Exact extraction](../../../lean/lean-4.34.1/Response/Regular/PivotCounts.lean) leaves $G(N,t)G(m,u)/G(2m,c)$. The second ratio is
$$
\frac{F(2u_{[z]})/F(u_{[z]})}{F(2m)/F(m)}
\prod_{b\in S}F(u_b).
$$
Both quotients tend to $\sqrt2$. Applying [the Stirling limit](../../../lean/lean-4.34.1/Response/Regular/PivotScale.lean) to all other factors gives the displayed formula. [The support calculation](../../../lean/lean-4.34.1/Response/Regular/PivotPortScale.lean) permits inadmissible letters with identically zero counts.

This theorem gives the coefficient at the lattice point. Summing its local Gaussian approximation and checking the sharp conditioning moments require additional estimates.
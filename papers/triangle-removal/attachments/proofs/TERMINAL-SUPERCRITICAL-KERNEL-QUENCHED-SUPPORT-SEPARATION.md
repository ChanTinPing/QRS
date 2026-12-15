# A quenched support separation from the triangle-vetoed ER kernel

**New result, for independent review.** For fixed sufficiently large supercritical mean degree, the genuine full length-marked kernel and the direct triangle-free-conditioned kernel are asymptotically separated in TV **given the true host**. The separating event uses the actual host's support of possible induced cores. It is not an annealed test on the kernel alone and does not concern the regime just above one.

## 1. Statement

Given the true terminal host $G$ on $n$ vertices, take the uniform exact $r$-site sample with $rD/n\to\lambda>1$ fixed and $p_G=D/(n-1)$. Let $\mathsf K_{\rm true}$ be its full unlabelled giant kernel with all original chain lengths, and $\mathsf K_{\rm TF}$ the same observation in $G(r,p_G)$ conditioned triangle-free. Let $y=1-e^{-\lambda y}$, $z=\lambda y$, and
$$
                   c_2=1-(1+z)e^{-z},\qquad
                   e_2=\lambda y^2/2 .
$$
If $e_2>2c_2$, then
$$
     d_{\rm TV}\bigl(\mathcal L(\mathsf K_{\rm true}\mid G),
                      \mathcal L(\mathsf K_{\rm TF}\mid G)\bigr)
                                     \longrightarrow1        \tag{1}
$$
in probability over the genuine host. The second conditioning fixes only the parameter $p_G$ of the independent reference. The inequality is equivalent to $\lambda>\lambda_*$, where $\lambda_*=3.6951339\ldots$. By the triangle-veto equivalence, the same conclusion compares the true kernel to the ordinary ER marked kernel conditioned **only** to contain no expanded triangle in its giant.

## 2. Support and direct probability budgets

Under either fixed-parameter model, the genuine core theorem or the [strictly supercritical ER theorem](https://arxiv.org/abs/1202.6112) gives a giant core with branching vertices whp. The true core vertex and edge counts are $c_2r+o_{\mathbb P}(r)$ and $e_2r+o_{\mathbb P}(r)$; use the conditional genuine version for the true host. A nonempty giant core with branching vertices is recovered, up to graph isomorphism, by expanding all its marked kernel chains. In the true sample its whole labelled core $H$, including every edge between core vertices, is exactly $G[V(H)]$: the selected graph was induced, and iterative leaf deletion leaves the subgraph induced by the surviving vertex set. In particular knowing the core vertex set in the host already specifies its kernel and all the chain lengths.

Fix a small constant $\varepsilon>0$ with $e_2-2c_2-3\varepsilon>0$. Define $\mathcal A_G$ to be the **host-dependent** set of length-marked kernels whose expansions are isomorphic to $G[T]$ for some host subset $T$ with
$$
       (c_2-\varepsilon)r\le |T|\le(c_2+\varepsilon)r,\qquad
       (e_2-\varepsilon)r\le e(G[T])\le(e_2+\varepsilon)r .
\tag{2}
$$
Exclude unexpanded kernel-convention outcomes from this event. Its true conditional probability is $1-o(1)$ by the genuine core theorem and the exact induced identity just proved.

Since $n\asymp r^2$ and $c_2>0$ is fixed, the number of possible host subsets in (2), even without the edge restriction, is at most
$$
 \sum_{k\le(c_2+\varepsilon)r}\binom{n}{k}
                    \le \exp\bigl((c_2+\varepsilon)r\log r+O(r)\bigr).
\tag{3}
$$
Fix any one of these induced graphs with $k$ vertices and $e$ edges in the typical window. If the direct marked kernel expands to a graph isomorphic to it, the direct entire block contains a copy of this fixed graph. Give the fixed graph an arbitrary labelled representative and union over its at most $(r)_k$ injective positions in the sampled block. Before the triangle conditioning, each event of containing all prescribed edges has probability $p_G^e$; nonedges and the giant/core restrictions have only been dropped for this upper bound. The triangle-absence probability is bounded away from zero at fixed $\lambda$. Thus the probability of this expansion under the conditioned direct law is at most
$$
       \frac{(r)_k p_G^e}{\mathbb P\{G(r,p_G)\text{ triangle-free}\}}
       \le \exp\bigl(-(e_2-c_2-2\varepsilon)r\log r+O_\lambda(r)\bigr),
\tag{4}
$$
using $p_G=(\lambda+o(1))/r$. This count does not assume the expanded graph came with sample labels and does not need an automorphism estimate: all injections of the one representative are included. Combining (3) and (4) gives $\mathbb P(\mathsf K_{\rm TF}\in\mathcal A_G)=o(1)$, with a positive $r\log r$ margin. This proves (1).

The threshold calculation is elementary. Since $\lambda=z/(1-e^{-z})$ is increasing on $z>0$, the difference $2(e_2-2c_2)$ is
$$
                       z-4+(4+3z)e^{-z}.
$$
Its derivative is $1-(1+3z)e^{-z}$, which decreases at first and then increases to one (its derivative has the sign of $3z-2$). Consequently the displayed function first decreases from zero and then increases through exactly one positive root, $z_*=3.593512\ldots$. The converted mean-degree threshold is $\lambda_*=z_*/(1-e^{-z_*})=3.695134\ldots$.

The event $\mathcal A_G$ depends on knowing the actual realized host; averaging over hosts could enlarge its support dramatically. Thus (1) is a genuine quenched full-kernel separation from the already triangle-vetoed direct law, not an annealed separation based on observing the kernel alone. It gives no comparison in the range $1<\lambda\le\lambda_*$, and the threshold is a sufficient entropy threshold, not a necessary one.

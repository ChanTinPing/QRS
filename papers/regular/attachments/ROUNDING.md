# Rounding reversible types for every admissible size

The first moment needs integer counts of words whose total port histogram is unchanged by reversal. An empirical distribution close to a real solution need not preserve exact linear constraints after rounding. We give an elementary construction for all sample sizes.

## Subtract the first occurrence of the defect

Let $A$ be any finite integer matrix indexed by rows $j$ and letters $x$. Suppose $p$ is a probability vector, $Ap=0$, and one letter $z$ with $p_z>0$ has zero column. The theorem [balanced_integer](../../../lean/lean-4.34.1/Response/Regular/BalancedInteger.lean) gives a constant $B$ such that for every $N$ there are nonnegative integer counts $t$ with

* $\sum_x t_x=N$ and $At=0$,
* $|t_x-Np_x|\le B$ and $p_x=0\Rightarrow t_x=0$,
* every $t_x$ except possibly $t_z$ even.

Set $y_N=\lfloor Np/2\rfloor$ componentwise. The defect $Ay_N$ is integral and its $j$th coordinate has absolute value at most $\sum_x|A_{jx}|$. For the observed defect take the **first** $m$ such that $Ay_m=Ay_N$. Then $m\le N$ and $m$ is bounded independently of $N$, since the set of possible defects is finite. Thus $u=2(y_N-y_m)$ is nonnegative, exactly balanced and even. Its total is at most $N$ and the shortfall is at most $|X|(m+2)$. Add the shortfall to the count of $z$. This proves all assertions without a description of a basis for the integer kernel.

For each fixed $\eta>0$ the resulting empirical probabilities $\widehat p$ eventually satisfy
$$
 e^{-\eta}p_x\le\widehat p_x\le e^\eta p_x .
$$
[The mode estimate](../../er/attachments/TYPES.md) then gives independent probability at least $(N+1)^{-|X|}e^{-\eta N}$ for this exact type.

## Reversible port histograms

Each word $x$ has $d$ ordered slots, each carrying a label $a$. Let $A_{ax}$ be the count of $a$ minus the count of its reverse in $x$. If the induced mean label law is symmetric and $z$ carries one self-reversing label throughout, the preceding argument applies. The total number of slots is even. Counts of all labels except the blank label are even by construction, so the blank count is even as well. Theorem [balanced_words](../../../lean/lean-4.34.1/Response/Regular/BalancedWords.lean) supplies a symmetric empirical label law $\ell$ realized also by a table of half the size. It handles zero-probability words.

## Compatibility lower bound

Let $w$ be a tape of $2M$ labels $(a,b)$ with a symmetric type $\ell$ admitting that half-size table. Let $\theta$ be any strictly positive input weights, $q>0$ and $\mu$ a probability law on labels with
$\mu_{ab}=\theta_a\theta_b/q$ on the support of $\ell$. By Gibbs' inequality and symmetry,
$$
 2\sum_{ab}\ell_{ab}\log\theta_a-\log q
 \le -H(\ell).
$$
Hence $\prod_{i=1}^{2M}\theta_{w_i^{(1)}}\le q^M e^{-M H(\ell)}$. The half-size table and [the paired histogram estimate](../../er/attachments/TYPES.md) give
$$
 \prod_{i=1}^{2M}\theta_{w_i^{(1)}}
 \le q^M (M+1)^{|\mathcal A|}\Pr(\text{uniform pairing reverses }w),
$$
where $|\mathcal A|$ is the number of ordered pair labels. This [lower estimate](../../../lean/lean-4.34.1/Response/Regular/ReversalLower.lean) loses only a polynomial factor in the pairing step, even if some empirical entries vanish.

The results here supply the finite ingredients. Specializing the balance equations to the warning fixed point and estimating the remaining empirical and pruning restrictions are additional tasks.
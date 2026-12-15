# What does one more constraint change?

[All papers](../README.md) · [Shared arguments](#shared-arguments) · [Theory](../qrs/README.md) · [Where each proof uses QRS](../qrs/attachments/APPLICATIONS.md)

A graph has two vertices whose colours are each uniform on red, green and blue in a uniformly chosen proper colouring. Can we join them by an edge?

Take a triangle and add a fourth vertex adjacent to two of its vertices. The two vertices opposite the shared edge always receive the same colour. Joining them destroys every colouring. On the other hand, if the vertices lie in distinct components, joining them preserves two thirds of the colourings. Both examples have the same one-vertex marginals.

The difference is visible as soon as we ask about the **response** to the proposed edge. Let $\Omega$ be the colourings before the change and let $A$ be the event of equality at its ends. For nonempty $\Omega$ the fraction retained is

$$
\frac{|\Omega\setminus A|}{|\Omega|}=1-\Pr_\Omega(A).
$$

For two additions, the difference between the sum of the separate losses and the joint loss is exactly $\Pr_\Omega(A\cap B)$. This gives a way of measuring dependence by changing constraints. After the first addition one must compute the next loss on the surviving set. Even this elementary example distinguishes the distribution of a graph followed by a uniform solution from a uniform distribution on graph–solution pairs. The latter biases graphs in proportion to their number of solutions.

## What can be forgotten?

Imagine stopping a proof halfway up a probability tree. Two lower subtrees can be exchanged exactly if every remaining experiment gives the same answer after the exchange. This turns the choice of a summary into a testable question. List the operations still allowed, prove that their answers can be computed from the summary, and prove that each operation produces another valid summary.

There are two different checks. The first is whether the same query has the same answer in the same environment. The second is whether replacing many subtrees can accumulate error. The studies use different summaries. A comparison of random priorities may retain a record of failed joint tests. A star can retain just two probabilities. For a family of pair queries a mass and a matrix can suffice.

[What to retain at a cut](cuts.md) works through the last example. It explains how to combine branches at zero surviving mass and why, under entrywise multiplicative control, a simultaneous approximation need not pay for the number of substitutions.

The [finite QRS theorem](../qrs/README.md) gives a converse when every test on completed answers is allowed. [The application guide](../qrs/attachments/APPLICATIONS.md) shows which tests occur in each proof.

## A way to design a proof

Chan Tin Ping organized the work around four choices. Each one can change the others.

1. **Representation.** Which pieces of information must different parts of the argument share? A random permutation can be exposed by giving each object a priority. Two appearances of one object must then use the same priority. For a fixed graph one can instead work with its entire space of colourings.
2. **Query.** What observation would decide the claim? For a total count, one random position gives its mean. Two independent positions in the same instance give its second moment. To find the largest count, specify the rare event at a candidate location and the number of locations over which it must hold.
3. **Response.** Choose a change that exposes the missing joint information. Compare the number of solutions lost with the number that can still extend across the changed boundary. When both counts describe the same experiment, they constrain which local worst cases can occur together.
4. **Error.** Start at the last inequality. How small must an error be there? A discrepancy of order $o(1)$ can swamp a rare probability. An estimate on a logarithmic scale can suffice when any fixed amount of slack in the density is available. Determine which errors accumulate and which cancel before taking absolute values.

These choices apply to deterministic constraints as well. Randomness may come from the problem, from a way of inspecting a fixed instance, or from a construction inside a proof. No general threshold theorem is assumed.

## Why the two greedy proofs stop at different times

The sum-free and cube processes both accept one uniformly chosen legal object at a time. In each, acceptance at an early time gives evidence about what will still be possible at the end. How much of the early history is worth proving accurate?

In the sum-free process put $N=2n$ and $L=\log N$. [The trajectory estimate](../sumfree/README.md) tracks the process through
$$
 j=\left\lfloor\sqrt{(2N/3)(L/2-R)}\right\rfloor,\qquad R=o(L).
$$
Already $j/\sqrt{n\log n}\to\sqrt{2/3}$. It would be tempting to bound the rest of the process by counting the choices still legal at step $j$. The size predicted by the trajectory there is of order $\sqrt N\,e^R$, far too large for the chosen $R$. A choice can be legal at the cutoff yet have little chance of admission. The proof therefore studies how the remaining choices block one another. The final contribution must be negligible compared with $j$, because the question asks for its leading constant.

For the cube, a small constant fraction of the final scale is already useful. First expose just the edges whose clocks fall in a short initial interval and determine which of them are accepted. Now fix a vertex and a set of directions whose incident edges have not yet been examined. For each pair of these directions, examine the opposite corner of their coordinate square. If its two edges were both accepted early, the two proposed edges at our vertex cannot both be accepted late. A large set of late directions would require **all** these pair tests to fail. [The cube argument](../cube/README.md) controls this rare event even after earlier tests have failed. This is why the upper bound can work without following the typical trajectory to the end.

The same question about the terminal count has led to two quite different intermediate observations. In one argument we need the expected further growth. In the other we need to exclude a large family of mutually compatible late choices.

## A calculation shared by the sparse colouring papers

An incoming letter with parameter $u$ is a wildcard with probability $u$, and otherwise a uniformly chosen colour. For independent letters with given parameters let $Z$ be the probability that a colour is missing, and $\beta$ the conditional probability that at least two are missing given at least one. Append a letter of parameter $v$.

The valid list can fail only when it had a unique missing colour and the new letter supplies it. Consequently

$$
Z_{\mathrm{new}}=Z\left(1-\frac{(1-\beta)(1-v)}k\right).
$$

[The Lean proof](../../lean/lean-4.34.1/Response/ER/Star.lean) keeps a finite set of missing colours and erases a colour at each hard letter. It also proves $Z\ge(1-1/k)^j$ after $j$ letters for $k\ge2$. This makes division in the conditional probability legitimate. In the regular problem the recursion can be studied at equal input parameters. With Poisson degrees the output is itself a distribution. The elementary identity explains both calculations, while the transfer from local messages to the existence of a colouring requires separate arguments.

## When the observation changes the law

Our account of [Query–Response Systems (QRS)](records.md) distinguishes a table of output masses, a posterior conditional on success and the law of that posterior. It traces the hypotheses needed to pass from each to the next.

In 3-SAT, a clause removes one of eight assignments of three distinct variables. What matters after other constraints are present is how much probability that forbidden assignment carries. At a star let $L$ be the likelihood ratio of its new observations to its baseline. Suppose a fresh pair of inputs multiplies the ratio by $B$. With $\ell(x)=x\log x$, setting $\ell(0)=0$, we have
$$
 \ell(LB)=B\ell(L)+L\ell(B).
$$
Compare two ways of observing the fresh inputs that preserve their prior means. In the first term the mean of $B$ is unchanged once we fix the old star and the fresh priors. In the second, $L$ weights the old star exactly as it must be sampled after observation. Replacing it by its mean would lose its correlation with the outgoing message. The [stationarity calculation](posterior-gram.md) turns the surviving term into a sum of squares. At a maximum the squared differences must vanish. Determining the **value** of that maximum then requires [separate sign estimates](../sat3/README.md).

The [verification table](../../VERIFICATION.md) lists which transfers have been checked. In each study the last question is the same. After the comparison, what has been proved about the original random experiment?

## Comparing examples

For the difference between a sample and its host, compare §§2 and 3 of [triangle removal](../triangle-removal/README.md). For an insertion that changes many choices at once, see [Zigzag’s shared-environment calculation](../zigzag/attachments/SHARED-ENVIRONMENTS.md). To see what an observation can reveal after auxiliary information is hidden, compare [planted graphs](observation.md) with [planted formulas](../sat3/attachments/planting/TYPED-PLANTING.md).

## Shared arguments

Choose a note by what the next step of the proof needs. These are supporting arguments, not additional papers.

| Question | Argument |
|---|---|
| Which operations take us from a local record to a bound on the whole experiment? | [From a record to a variational bound](records.md) |
| Must a summary keep correlations as well as total weight? | [Mass and a matrix at a cut](cuts.md) |
| What can be inferred from the observed matching alone? | [Observed entropy](observation.md), with [an alternative using a fixed block](fixed-block.md) |
| How do estimates on separate rows control pairs of colourings? | [Mixed overlaps](overlap.md) |
| Why does maximization force a stationarity equation? | [The posterior Gram argument](posterior-gram.md) |

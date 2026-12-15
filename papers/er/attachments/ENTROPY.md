# Why deeper histories reduce the counting exponent

Here is a finite version of the monotonicity argument in [ER II §2](ER-LOCAL.md). It allows one word or an arbitrary number of replicas. It is important to charge an edge only after specifying the information available from its two ends.

Let $Y$ be the old information at a random root, $W$ the word, and $X_i$ the next layer of incoming branch $i$. Use a fixed nonempty set of $K$ slots, filling unused ones with a dummy symbol. Suppose the $X_i$ are independent conditional on $Y$. Let $P_i$ be any function of $Y,W$, for instance the pair of letters at slot $i$. Write
$$
 \Delta(W;X\mid Y)=H(W\mid Y)-H(W\mid Y,X).
$$
By exchanging the arguments of conditional mutual information, subadditivity, and projecting the word separately for each slot,
$$
 \Delta(W;(X_i)_i\mid Y)\ \ge\ \sum_i \Delta(P_i;X_i\mid Y).
$$
[Observe.lean](../../../lean/lean-4.34.1/Response/ER/Observe.lean) proves this using the log loss of a conditional predictor. It takes the product of the individual conditional distributions of $X_i$ given $Y,W$ as a trial distribution for the vector. Rows with no mass need not be filled in. Independence is used **before** revealing the word.

Now point at an independent uniform slot $i$, with $M=P_i$, $V=X_i$. Let $U$ be the pair of old edge histories, and $Z$ the next outgoing layer. The pair $(U,Z)$ carries precisely $(i,Y)$, since the back position is included. The sides are independent given $U$. This time the chain rule gives
$$
 \Delta(M;V,Z\mid U)
 \le \Delta(M;V\mid U,Z)+\Delta(M;Z\mid U,V).
$$
In fact $H(V\mid U,Z)=H(V\mid U)$, while giving $Z$ as additional information can only reduce $H(V\mid U,M)$. Reversal makes the two terms on the right equal. By [pointing at a uniform slot](../../../lean/lean-4.34.1/Response/ER/Pointed.lean) the first is exactly the average of the $K$ slot terms at the root.

It follows that extending the histories cannot increase
$$
 H(W\mid Y)-\frac K2 H(M\mid U).
$$
At unused slots keep a distinct dummy tag in the old histories, retain the slot and old root information there, and use constant port and new layers. Dummy slots contribute zero to the conditional entropy. If the mean degree is $d$, the real slots have probability $d/K$, giving the usual coefficient $d/2$ for the edge law conditional on a real slot.

[Information.lean](../../../lean/lean-4.34.1/Response/ER/Information.lean) proves the finite comparison assuming a measure-preserving reversal on the pointed space. It uses equality of information partitions, so the two encodings need not have matching types. Equivalently, one can refine atoms when constructing such a reversal. The passage to the unbounded tree and the construction of the marked process are separate steps. The comparison controls the full expression and does not imply monotonicity of a difference of replica rates.

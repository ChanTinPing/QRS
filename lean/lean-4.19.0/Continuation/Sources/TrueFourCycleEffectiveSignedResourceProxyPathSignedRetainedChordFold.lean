module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualChordGate
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

/-- Every retained length maps to one and only one real chord roster.
The guarded (n^{3/4}) budget is therefore paid once, not once per length. -/
theorem effective_proxy_signed_retained_chord_fold {n : ℕ} (hn : 1≤n)
    (g : Graph) :
    (∑ L∈effectiveProxyMixedRetainedLengths n,effectiveProxyActualChordEnvelope n (L-2) g) =
      ∑ k∈effectiveProxySignedActualChordIndices n,effectiveProxyActualChordEnvelope n k g := by
  classical
  unfold effectiveProxySignedActualChordIndices
  symm
  apply sum_image
  intro L hL K hK h
  obtain ⟨l,hl,_,_,_⟩ := (effective_proxy_mixed_retained_size hn).2 L hL
  obtain ⟨k,hk,_,_,_⟩ := (effective_proxy_mixed_retained_size hn).2 K hK
  change L-2=K-2 at h
  omega

#print axioms effective_proxy_signed_retained_chord_fold
end
end JSP960.TrueFourCycle

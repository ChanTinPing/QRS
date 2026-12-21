module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeHalfBrace
public import TrueFourCycleEffectiveSignedResourceProxyTetraNativePackedRole
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

theorem effective_tetra_native_active_equals_reference_moment
    (μ : TetraPortKey→Measure ℝ) (τ : Fin 3→ℝ) :
    tetraPackedActivePassive (effectiveTetraPackedLaw μ) id τ =
      effectiveTetraNativeMoment μ τ {0,1,2} -
      effectiveTetraNativeMoment μ τ {0}*effectiveTetraNativeMoment μ τ {1,2} := by
  have h12 : (1:Fin 3)∉({2}:Finset (Fin 3)) := by decide
  have h012 : (0:Fin 3)∉({1,2}:Finset (Fin 3)) := by decide
  simp only [effectiveTetraNativeMoment,tetraPackedActivePassive,id_eq,
    Finset.prod_insert h12,Finset.prod_insert h012,Finset.prod_singleton]

/-- Literal signed active/passive term, in exactly the ordered root roles
used by the native effective roster. Arbitrary per-role marginals are
allowed; reindexing transports them instead of assuming symmetry. -/
theorem effective_tetra_native_packed_active_phase (μ : TetraPortKey→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] (p : Equiv.Perm (Fin 3)) {D u v : ℝ}
    (hD : 0<D) (hu : 0≤u) (hv : 0≤v) (hvu : v≤u)
    (ht : effectiveLinkPhysicalTime D u∈Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D v∈Icc (0:ℝ) 1)
    (hCont : ∀ e,ContinuousOn (offLifetimeTail (μ e)) (Icc 0 1))
    (hQ : ∀ e,∀ s∈Icc (0:ℝ) 1,
      0<offLifetimeTail (μ e) s ∧ offLifetimeTail (μ e) s≤2*effectiveProxySafeProfile D s) :
    |tetraPackedActivePassive (effectiveTetraPackedLaw μ) p
      ![effectiveLinkPhysicalTime D u,effectiveLinkPhysicalTime D v,effectiveLinkPhysicalTime D v]|≤
      (1792/D^2)*Real.exp (-u)*(Real.exp (-v))^2*Real.exp u := by
  rw [show tetraPackedActivePassive (effectiveTetraPackedLaw μ) p _ =
      tetraPackedActivePassive (effectiveTetraPackedLaw (fun e=>μ (effectiveTetraPermute p e))) id _ from
    effective_tetra_packed_active_role_permute μ p _]
  rw [effective_tetra_native_active_equals_reference_moment]
  exact (effective_tetra_native_packed_half_brace_phase (fun e=>μ (effectiveTetraPermute p e))
    hD hu hv hvu ht hs (fun e=>hCont _) (fun e=>hQ _)).1

#print axioms effective_tetra_native_packed_active_phase
end
end JSP960.TrueFourCycle


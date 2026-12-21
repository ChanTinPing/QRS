module

public import TrueFourCycleEffectiveSignedResourceProxyPointwiseLocal
public import TrueFourCycleEffectiveSignedResourceProxyTetraTimeBills
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

/-- Reuse the existing local source theorem directly from the literal
physical Q(s) pointwise envelope. There is no global signed input here. -/
theorem effective_proxy_local_from_physical_seed_envelope
    {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]
    (Γ : Catalog (E:=E) (T:=T)) {D A : ℝ} (hD : 1≤D) (hA : 0≤A)
    (hSmall : (2*A)/D≤1/8)
    (hCount : ∀ e,((Γ.offers e).card:ℝ)≤2*D)
    (Ψ : ℝ→ℝ→E→T→ℝ) (C : ℝ→E→T→ℝ)
    (hψc : ∀ e q,Continuous (fun z : ℝ×ℝ=>Ψ z.1 z.2 e q))
    (hc : ∀ e q,Continuous (fun s=>C s e q))
    (hψ : ∀ t∈Icc (0:ℝ) 1,∀ s∈Icc 0 t,∀ e q,
      |Ψ t s e q|≤(A/D^2)*effectiveProxySafeProfile D s)
    (hC : ∀ s∈Icc (0:ℝ) 1,∀ e q,|C s e q|≤A/D^2) :
    EffectiveProxyLocalSource Γ D (6*A) Ψ C := by
  refine effective_proxy_local_source_from_pointwise Γ hD hA hSmall hCount Ψ C hψc hc hC ?_
  intro u hu v hv e q
  have hD' : 0<D := zero_lt_one.trans_le hD
  let φ := effectiveLinkPhysicalTime D
  have hφ : Monotone φ := by
    intro x y hxy
    unfold φ effectiveLinkPhysicalTime
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) 1) (by positivity)
  have ht := effective_proxy_phase_in_closed_unit hD' hu
  have hs := hφ hv.2
  have hφ0 : φ 0=0 := by simp [φ,effectiveLinkPhysicalTime]
  have H := hψ (φ u) ht (φ v) ⟨hφ0 ▸ hφ hv.1,hs⟩ e q
  rw [effective_proxy_safe_profile_phase hD' hv.1] at H
  refine H.trans ?_
  have Hexp : Real.exp (-v)≤Real.exp (-u)*Real.exp (-v)^2*Real.exp (2*u) := by
    rw [sq,←Real.exp_add,←Real.exp_add,←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hv.2])
  exact (mul_le_mul_of_nonneg_left Hexp (show 0≤A/D^2 by positivity)).trans_eq (by ring)

#print axioms effective_proxy_local_from_physical_seed_envelope
end
end JSP960.TrueFourCycle

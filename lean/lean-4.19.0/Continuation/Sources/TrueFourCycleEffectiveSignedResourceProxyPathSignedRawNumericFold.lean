module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRawLedger
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {T : Type*} [Fintype T]

/-- Translate the exact physical error ledger to the two grouped raw
signed scales. The common occupied model is entered only through its
signed grouped mass bound; the error components are genuine paid
absolute rosters and are kept separate in the hypotheses. -/
theorem effective_proxy_signed_raw_numeric_fold
    (Ψ C Aₚ Cₚ A₀ C₀ A₄ C₄ : T→Fin 3→ℝ)
    {D u H X W Y M : ℝ} (hD : 1≤D) (hu : u∈Set.Icc 0 (degreeGateNormHorizon D))
    (hM : 0≤M)
    (hA₀ : (∑ q,∑ i,|A₀ q i|)≤4*H*D*(Real.exp (-u))^2)
    (hC₀ : (∑ q,∑ i,|C₀ q i|)≤H*D*Real.exp (-u))
    (hAₚ : (∑ q,∑ i,|Aₚ q i-A₀ q i|)≤12*W*X*(Real.exp (-u))^2)
    (hCₚ : (∑ q,∑ i,|Cₚ q i-C₀ q i|)≤3*W*X*Real.exp (-u))
    (hA₄ : (∑ q,∑ i,|A₄ q i|)≤5376*Y*D*(Real.exp (-u))^2)
    (hC₄ : (∑ q,∑ i,|C₄ q i|)≤1536*Y*D*Real.exp (-u))
    (hΨ : (∑ q,∑ i,|Ψ q i-(Aₚ q i+A₄ q i)|)≤M)
    (hC : (∑ q,∑ i,|C q i-(Cₚ q i+C₄ q i)|)≤M) :
    ((∑ q,∑ i,|Ψ q i|)≤(4*H+12*W*X/D+5376*Y+3*M)*D*(Real.exp (-u))^2) ∧
    ((∑ q,∑ i,|C q i|)≤(H+3*W*X/D+1536*Y+3*M)*D*Real.exp (-u)) := by
  let Q := Real.exp (-u)
  have hD₀ : 0<D := by linarith
  have hQ : Q∈Set.Icc (0:ℝ) 1 := ⟨Real.exp_nonneg _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1)⟩
  have hLow := effective_proxy_signed_residual_terminal_floor hD hu
  have hEq₁ : 4*H*D*Q^2+12*W*X*Q^2+5376*Y*D*Q^2=
      (4*H+12*W*X/D+5376*Y)*D*Q^2 := by field_simp [hD₀.ne']; ring
  have hEq₂ : H*D*Q+3*W*X*Q+1536*Y*D*Q=
      (H+3*W*X/D+1536*Y)*D*Q := by field_simp [hD₀.ne']; ring
  have hAbsorb := effective_proxy_signed_raw_error_absorb hQ hD₀ hLow hEq₁.le hEq₂.le hM
  constructor
  · refine (effective_proxy_signed_raw_ledger Ψ Aₚ A₀ A₄ hA₀ hAₚ hA₄ hΨ).trans ?_
    exact hAbsorb.1.trans_eq (by ring)
  · refine (effective_proxy_signed_raw_ledger C Cₚ C₀ C₄ hC₀ hCₚ hC₄ hC).trans ?_
    exact hAbsorb.2.trans_eq (by ring)

#print axioms effective_proxy_signed_raw_numeric_fold
end
end JSP960.TrueFourCycle

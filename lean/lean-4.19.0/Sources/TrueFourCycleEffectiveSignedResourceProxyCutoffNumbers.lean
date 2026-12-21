module

public import TrueFourCycleEffectiveRelativeCorePhysicalNumbers
public import TrueFourCycleEffectiveSignedResourceProxyBootstrapNumbers
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

/-- The shared thin-cut power reserve already yields the local Picard
window margin, with p≤N^v and the exact D^{-1/4} clip radius. -/
theorem effective_proxy_cutoff_numbers {v : ℝ} (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
      let D := sharedBFLD N i
      let X := (N:ℝ)^v
      let ρ := D^(-(1/4):ℝ)
      768≤D ∧ 0<ρ ∧ 6*ρ≤1/100 ∧ 144*X≤Real.sqrt D*ρ := by
  filter_upwards [effective_core_physical_numbers hv hvε] with N h
  intro i hi D X ρ
  obtain ⟨hD,hX,_,_,_,hR,_,_⟩ := h i hi
  change 0<D at hD
  change 1≤X at hX
  change X^5/D≤1/10^12 at hR
  have hR' := (div_le_iff₀ hD).mp hR
  have hXP : 1≤X^5 := one_le_pow₀ hX
  have hDn : (10:ℝ)^12≤D := by norm_num at hR'; nlinarith only [hR',hXP]
  have hr : 0<ρ := Real.rpow_pos_of_pos hD _
  have hRs : Real.sqrt D*ρ=D^(1/4:ℝ) := by
    unfold ρ
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hD]; norm_num
  have hRP : (D^(1/4:ℝ))^4=D := by
    rw [←Real.rpow_natCast (D^(1/4:ℝ)) 4,←Real.rpow_mul hD.le]
    norm_num
  have hRoot (r : ℝ) (h₄ : r^4≤D) : r≤D^(1/4:ℝ) := by
    apply le_of_not_gt
    intro H
    have h := pow_lt_pow_left₀ H (Real.rpow_nonneg hD.le _) (by norm_num : (4:ℕ)≠0)
    rw [hRP] at h
    exact (not_lt_of_ge h₄) h
  have hLarge : 600≤D^(1/4:ℝ) := hRoot 600 (by norm_num at hDn ⊢; linarith)
  have hTiny : 6*ρ≤1/100 := by
    unfold ρ
    rw [Real.rpow_neg hD.le,←div_eq_mul_inv]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hD _)).mpr
    linarith
  refine ⟨by norm_num at hDn; linarith,hr,hTiny,?_⟩
  rw [hRs]
  apply hRoot _
  have hX4 : X^4≤X^5 := pow_le_pow_right₀ hX (by norm_num)
  have H : (144*X)^4≤(10:ℝ)^12*X^5 := by
    rw [mul_pow]
    calc
      _ ≤ (144:ℝ)^4*X^5 := mul_le_mul_of_nonneg_left hX4 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact H.trans (by norm_num at hR'; norm_num; nlinarith only [hR'])

#print axioms effective_proxy_cutoff_numbers
end
end JSP960.TrueFourCycle

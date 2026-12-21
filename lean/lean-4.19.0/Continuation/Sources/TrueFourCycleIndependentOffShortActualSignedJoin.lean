module

public import TrueFourCycleIndependentOffShortActualFieldLimit
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset MeasureTheory NormedSpace
open JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped BigOperators Classical Topology
noncomputable section

theorem off_short_polynomial_field_width {I : Type*} [Fintype I] (S : ℝ) (hS : 0≤S)
    (M : ℕ) (g : ℕ→I→ℝ) :
    (∑ e,|∑ m∈range M,(-S)^m*g m e|) ≤
      ∑ m∈range M,S^m*(∑ e,|g m e|) := by
  refine (Finset.sum_le_sum fun e _=>Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp_rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg hS]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- The homogeneous nonempty long-trunk kernel is controlled before
pairing with the gradient. The other two vectors are paid in their
actual absolute norms; no pointwise small coefficient is asserted. -/
theorem off_short_actual_signed_field_join {v : ℝ} (hv : 0<v) :
    ∀ᶠ N : ℕ in atTop,∀ i G,offDeepWheelGood N i G →
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      let S := degreeGateNormHorizon h
      let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ h=> (Finset.mem_filter.mp h).2
      let K (u : ℝ) : Matrix (CutEdge G) (CutEdge G) ℝ := fun e f =>
        (exp ℝ ((-(S-u)) • physicalTransition G T hw h)) (Pi.single f 1) e
      ∀ M (root localField : ℕ→CutEdge G→ℝ) (ρ σ : CutEdge G→ℝ) (q B : ℝ),
      0≤S → 0≤q → (∑ e,|ρ e|)≤B →
      (∀ e,σ e=q*((∑ m∈range M,(-S)^m*root m e) -
        ∫ u in (0:ℝ)..S,∑ f,K u e f*(∑ m∈range M,(-u)^m*localField m f))+ρ e) →
      (∑ e,|σ e|)≤
        q*((∑ m∈range M,S^m*(∑ e,|root m e|)) +
          (N:ℝ)^v*S*(∑ m∈range M,S^m*(∑ e,|localField m e|))) + B := by
  filter_upwards [off_fresh_short_native_signed_transport hv] with N hSig
  intro i G hg h S T hw K M root localField ρ σ q B hS hq hPay hDecomp
  let R (e : CutEdge G) := ∑ m∈range M,(-S)^m*root m e
  let F (e : CutEdge G) :=
    ∫ u in (0:ℝ)..S,∑ f,K u e f*(∑ m∈range M,(-u)^m*localField m f)
  have hL : (∑ e,|F e|)≤_ := hSig i G hg hS M localField
  have hR : (∑ e,|R e|)≤_ := off_short_polynomial_field_width S hS M root
  calc
    _ ≤ ∑ e,(q*(|R e|+|F e|)+|ρ e|) := by
      apply Finset.sum_le_sum
      intro e _
      rw [hDecomp]
      change |q*(R e-F e)+ρ e|≤_
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul,abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) hq
    _ = q*((∑ e,|R e|)+(∑ e,|F e|))+(∑ e,|ρ e|) := by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hR hL) hq) hPay

end
end JSP960.TrueFourCycle

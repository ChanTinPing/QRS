module

public import TrueFourCycleEffectivePhysicalAnchorPolylog
public import TrueFourCycleEffectivePhysicalResolving
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

theorem effective_column_abs_sub_le {I : Type*} [Fintype I] (A B : Matrix I I ℝ) (j : I) :
    columnAbs (A-B) j≤columnAbs A j+columnAbs B j := by
  unfold columnAbs
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [Matrix.sub_apply,sub_eq_add_neg,abs_neg] using abs_add_le (A i j) (-B i j)

theorem effective_fixed_word_tiny_power {I : Type*} [Fintype I] [Nonempty I]
    {N γ : ℝ} (hN : 1≤N) (hI : (Fintype.card I : ℝ)≤N)
    {R : ℕ} (hR : 1≤γ*(R:ℝ)) :
    ((N:ℝ)^(-γ))^R ≤ (Fintype.card I : ℝ)⁻¹ := by
  have hn := zero_lt_one.trans_le hN
  have hi : (0:ℝ)<Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [←Real.rpow_mul_natCast hn.le]
  calc
    _ ≤ N^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    _ = N⁻¹ := by rw [Real.rpow_neg_one]
    _ ≤ (Fintype.card I : ℝ)⁻¹ := inv_anti₀ hi hI

theorem effective_physical_ratio_fixed_word
    {N Δ : ℕ} (g : Graph) (os : Finset Offer) (hw : ∀ a∈os,Eligible g a)
    (hPool : ∀ a,Eligible g a→a∈os) (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (hBounds : ∀ e∈g.toFinset,e.2<N) (hΔ : ∀ e∈g.toFinset,(edgeHitChoices os e).card≤Δ)
    (D : ℝ) (hD : 0<D) (hΔD : (Δ:ℝ)*D⁻¹≤2)
    (u : GraphVertex g) (θ : CutEdge g→ℝ→ℝ)
    {ε γ : ℝ} (hε : 0≤ε) (hε1 : ε≤1) (hN : 1≤N)
    (hθ : ∀ e t,|θ e t-1|≤ε)
    (hW : ‖localLinkDiscrepancy (physicalTransition g os hw D) (graphLeft g) (graphRight g) u‖
      +3*ε*((Δ:ℝ)*D⁻¹)≤(N:ℝ)^(-γ))
    (ts : List ℝ) (hK : 1≤γ*(ts.length:ℝ)) (i j : effectivePhysicalSpoke g u) :
    let W := fun t=>effectiveWeightedLink (effectivePhysicalLink g u D)
      (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
    |(ts.map W).prod i j| ≤ (1+(ts.length:ℝ)*10^ts.length)*(Fintype.card (effectivePhysicalSpoke g u):ℝ)⁻¹ := by
  intro W
  letI := effective_physical_spoke_nonempty g u
  have hCard : (Fintype.card (effectivePhysicalSpoke g u):ℝ)≤N := by
    exact_mod_cast effective_physical_spoke_card_le N g u hSort hBounds
  have hN' : (1:ℝ)≤N := by exact_mod_cast hN
  have hLen := effective_fixed_word_tiny_power hN' hCard hK
  have hCap : (1+3*ε)*((Δ:ℝ)*D⁻¹)≤8 := by
    calc
      _ ≤ 4*2 := mul_le_mul (by linarith) hΔD (by positivity) (by norm_num)
      _ = _ := by norm_num
  have h (t : ℝ) := effective_physical_weighted_bounds g os hw hPool hSort hBounds hΔ D hD u
    (effectivePhysicalArrivalRatio g u θ t) (effectivePhysicalRimRatio g u θ t)
    hε hε1 (fun i j=>hθ j.1 t) (effective_physical_rim_ratio_close g u θ hε hθ t)
  have hP := (effective_flat_projection_two_marginals (I:=effectivePhysicalSpoke g u)).2
  change ∀ j,columnAbs (effectiveOperatorMatrix (effectiveFlatProjection : EffectiveEucEnd (effectivePhysicalSpoke g u))) j≤2 at hP
  simp only [effectiveFlatProjection,effective_operator_matrix_clm] at hP
  apply effective_fixed_word_resolves_from_directed_spectrum W ts (L:=10) (by norm_num)
    (Real.rpow_nonneg (by positivity) _) _ _ _ hLen i j
  · intro t a
    exact ((h t).1 a).trans (hCap.trans (by norm_num))
  · intro t a
    refine (effective_column_abs_sub_le _ _ _).trans ?_
    exact (add_le_add (((h t).2.1 a).trans hCap) (hP a)).trans_eq (by norm_num)
  · intro t
    exact (h t).2.2.trans hW

#print axioms effective_physical_ratio_fixed_word
end
end JSP960.TrueFourCycle

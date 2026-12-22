module

-- Source-only: every surviving overlap sector spanning a missing real link has exactly zero mass.
public import TrueFourCycleAdjacentOpenCovarianceLong
public import TrueFourCycleEffectiveSignedResourceProxyPathAbsentRimLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Filter Finset Set JSP960.BookPrivateCavity JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

private theorem adjacent_open_reflect_rim_bound {L : ℕ} (j : Fin L) {k l : ℕ}
    (h : L≤k+l) : j.val<k ∨ j.rev.val<l := by
  rw [Fin.val_rev]
  have hj := j.isLt
  omega

private theorem adjacent_open_left_rim_deadline {L : ℕ} (x : Fin L→ℝ) {k : ℕ}
    (t : ℝ) (j : Fin L) (h : j.val<k) :
    effectiveLeftDeadline x k t (.inr j)=some (x j) := by
  simp only [effectiveLeftDeadline,ite_eq_left h]

private theorem adjacent_open_right_rim_deadline {L : ℕ} (x : Fin L→ℝ) {l : ℕ}
    (t : ℝ) (j : Fin L) (h : j.rev.val<l) :
    effectiveRightDeadline x l t (.inr j)=some (x j) := by
  change effectiveLeftDeadline (fun i=>x i.rev) l t (.inr j.rev)=some (x j)
  rw [adjacent_open_left_rim_deadline _ _ _ h,Fin.rev_rev]

private theorem adjacent_open_merged_deadline_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) (d e : Option ℝ) (h : d=some x ∨ e=some x) (h0 : offLifetimeTail μ x=0) :
    effectiveDeadlineTail μ (effectiveDeadlineMerge d e)=0 := by
  unfold effectiveDeadlineTail
  rw [effectiveDeadlineSet_merge]
  apply le_antisymm _ ENNReal.toReal_nonneg
  rw [←h0]
  unfold offLifetimeTail
  apply ENNReal.toReal_mono (by simp)
  apply measure_mono
  rcases h with h|h
  · rw [h]
    exact Set.inter_subset_left
  · rw [h]
    exact Set.inter_subset_right

/-- A covered missing rim has zero tail at positive marks. The
single-tape joint and the product of independently marked left/right
probabilities both vanish; absence is not paid by a path enumeration. -/
theorem adjacent_open_missing_rim_probe_zeros {L : ℕ}
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (k l : ℕ) (t s : ℝ) (j : Fin L) (hCover : L≤k+l)
    (hZero : ∀ a:ℝ,0≤a → offLifetimeTail (ν (.inr j)) a=0) :
    let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
    (P (EffectiveJointProbeEvent k l t s)).toReal=0 ∧
    (P (EffectiveLeftProbeEvent k t)).toReal*(P (EffectiveRightProbeEvent l s)).toReal=0 := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let C : Fin L→Measure ℝ := fun _=>clockMeasure
  intro P
  have hUnit : ∀ᵐ x ∂Measure.pi C,∀ i,x i∈Ioc (0:ℝ) 1 := iid_clock_coordinates_unit
  have hL (hk : j.val<k) : (P (EffectiveLeftProbeEvent k t)).toReal=0 := by
    have H := effective_probe_left_probability_integral k t C ν
    change ((Measure.pi C).prod (Measure.pi ν) (EffectiveLeftProbeEvent k t)).toReal=0
    rw [H,←show (∫ _ : (Fin L→ℝ),(0:ℝ) ∂Measure.pi C)=0 from integral_zero _ _]
    apply integral_congr_ae
    filter_upwards [hUnit] with x hx
    unfold effectiveLeftMarkWeight
    split
    · apply Finset.prod_eq_zero (Finset.mem_univ (.inr j))
      rw [adjacent_open_left_rim_deadline x t j hk]
      exact hZero _ (hx j).1.le
    · rfl
  have hR (hl : j.rev.val<l) : (P (EffectiveRightProbeEvent l s)).toReal=0 := by
    have H := effective_probe_right_probability_integral l s C ν
    change ((Measure.pi C).prod (Measure.pi ν) (EffectiveRightProbeEvent l s)).toReal=0
    rw [H,←show (∫ _ : (Fin L→ℝ),(0:ℝ) ∂Measure.pi C)=0 from integral_zero _ _]
    apply integral_congr_ae
    filter_upwards [hUnit] with x hx
    unfold effectiveRightMarkWeight
    split
    · apply Finset.prod_eq_zero (Finset.mem_univ (.inr j))
      rw [adjacent_open_right_rim_deadline x s j hl]
      exact hZero _ (hx j).1.le
    · rfl
  have hJ : (P (EffectiveJointProbeEvent k l t s)).toReal=0 := by
    have H := effective_probe_joint_probability_integral k l t s C ν
    change ((Measure.pi C).prod (Measure.pi ν) (EffectiveJointProbeEvent k l t s)).toReal=0
    rw [H,←show (∫ _ : (Fin L→ℝ),(0:ℝ) ∂Measure.pi C)=0 from integral_zero _ _]
    apply integral_congr_ae
    filter_upwards [hUnit] with x hx
    unfold effectiveJointMarkWeight
    split
    · apply Finset.prod_eq_zero (Finset.mem_univ (.inr j))
      refine adjacent_open_merged_deadline_zero _ (x j) _ _ ?_ (hZero _ (hx j).1.le)
      rcases adjacent_open_reflect_rim_bound j hCover with hh|hh
      · exact Or.inl (adjacent_open_left_rim_deadline x t j hh)
      · exact Or.inr (adjacent_open_right_rim_deadline x s j hh)
    · rfl
  refine ⟨hJ,?_⟩
  rcases adjacent_open_reflect_rim_bound j hCover with hh|hh
  · rw [hL hh,zero_mul]
  · rw [hR hh,mul_zero]

/-- As an unrestricted label word, a missing physical move makes the
entire common signed covariance exactly zero. No repeat/chord error
is allocated to a nonexistent underlying link. -/
theorem adjacent_open_missing_rim_covariance_zero {L : ℕ}
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (t s : ℝ) (j : Fin L)
    (hMissing : ∀ a:ℝ,0≤a → offLifetimeTail (ν (.inr j)) a=0) :
    adjacentOpenPathCovariance ν t s=0 := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hEq := effective_path_covariance_sector_sum t s (fun _ : Fin L=>clockMeasure) ν
  dsimp only at hEq
  unfold adjacentOpenPathCovariance
  dsimp only
  rw [hEq]
  let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
  have hSpoke (k l : Fin (L+1)) :
      (if k.val+l.val=L then (-1:ℝ)^L*((P (EffectiveJointProbeEvent k.val l.val t s)).toReal-
        (P (EffectiveLeftProbeEvent k.val t)).toReal*(P (EffectiveRightProbeEvent l.val s)).toReal) else 0)=0 := by
    by_cases hk : k.val+l.val=L
    · rw [ite_eq_left hk]
      have h := adjacent_open_missing_rim_probe_zeros ν k.val l.val t s j hk.ge hMissing
      dsimp only at h
      change (P (EffectiveJointProbeEvent k.val l.val t s)).toReal=0 ∧
        (P (EffectiveLeftProbeEvent k.val t)).toReal*(P (EffectiveRightProbeEvent l.val s)).toReal=0 at h
      rw [h.1,h.2,sub_zero,mul_zero]
    · exact ite_eq_right hk
  have hFace (k l : Fin (L+1)) :
      (if k.val+l.val=L+1 then (-1:ℝ)^(L+1)*(P (EffectiveJointProbeEvent k.val l.val t s)).toReal else 0)=0 := by
    by_cases hk : k.val+l.val=L+1
    · rw [ite_eq_left hk]
      have h : (P (EffectiveJointProbeEvent k.val l.val t s)).toReal=0 :=
        (adjacent_open_missing_rim_probe_zeros ν k.val l.val t s j (by omega) hMissing).1
      rw [h,mul_zero]
    · exact ite_eq_right hk
  have hDup (k l : Fin (L+1)) :
      (if L+1≤k.val+l.val then (-1:ℝ)^(k.val+l.val)*
        ((P (EffectiveLeftProbeEvent k.val t)).toReal*(P (EffectiveRightProbeEvent l.val s)).toReal) else 0)=0 := by
    by_cases hk : L+1≤k.val+l.val
    · rw [ite_eq_left hk]
      have h : (P (EffectiveLeftProbeEvent k.val t)).toReal*(P (EffectiveRightProbeEvent l.val s)).toReal=0 :=
        (adjacent_open_missing_rim_probe_zeros ν k.val l.val t s j (by omega) hMissing).2
      rw [h,mul_zero]
    · exact ite_eq_right hk
  unfold P at hSpoke hFace hDup
  simp only [hSpoke,hFace,hDup,Finset.sum_const_zero,add_zero,sub_zero]

theorem adjacent_open_physical_word_missing_covariance_zero {L : ℕ}
    (g : Graph) (v : GraphVertex g) (law : CutEdge g→Measure ℝ)
    [∀ e,IsProbabilityMeasure (law e)] (w : Fin (L+1)→effectivePhysicalSpoke g v)
    (t s : ℝ) (j : Fin L)
    (hMissing : edge (offEndpoint v.val (w j.castSucc).1.1)
      (offEndpoint v.val (w j.succ).1.1)∉g.toFinset) :
    adjacentOpenPathCovariance
      (effectiveLabelPathLifetimes w (fun e=>law e.val) (effectiveProxyFullRimLaw g v law)) t s=0 := by
  apply adjacent_open_missing_rim_covariance_zero _ t s j
  intro a ha
  change offLifetimeTail (effectiveProxyFullRimLaw g v law (w j.castSucc) (w j.succ)) a=0
  rw [effective_proxy_full_rim_law_physical _ _ _ _ _ ha]
  unfold effectiveProxyRimField
  dsimp only
  rw [dite_eq_right (fun h=>hMissing h.2)]

#print axioms adjacent_open_missing_rim_probe_zeros
#print axioms adjacent_open_missing_rim_covariance_zero
#print axioms adjacent_open_physical_word_missing_covariance_zero
end
end JSP960.TrueFourCycle

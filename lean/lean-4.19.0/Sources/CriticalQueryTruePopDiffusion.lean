module

public import CriticalQueryCanonicalScheduleMGF
public import CriticalQueryActualSignedBatchBias
public import CriticalQueryActualSignedTally
@[expose] public section

/-!
# Genuine signed pop score versus host diffusion
This is the per-step bridge shared by the processed telescope and by
each actual cohort interval. Centering comes from the true conditional
mean, and old reads affect only the explicitly bounded drift.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem actual_centered_score_as_sets (g : V→ℝ) (U F H : Finset V) (k : ℕ) (hH : H⊆F) :
    centeredScore g F.toList U k H =
      (∑ z∈H,g z)-((k:ℝ)/U.card)*(∑ z∈F,g z) := by
  unfold centeredScore rawScore
  change weight (fun z=>g z*indicator H z) F.toList -
      ((k:ℝ)/U.card)*weight g F.toList = _
  rw [fifo_weight_finset _ _ F.nodup_toList,fifo_weight_finset _ _ F.nodup_toList,toList_toFinset]
  have hF : F.filter (fun z=>z∈H)=H := by
    ext z
    simp only [mem_filter]
    exact ⟨And.right,fun h=>⟨hH h,h⟩⟩
  simp only [indicator,mul_ite,mul_one,mul_zero,←sum_filter,hF]

theorem true_pop_signed_diffusion_bias (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {K : ℕ} (C : TrueChronology G univ S K) (x0 : V) (i : ℕ)
    (hi : i∈C.popIndices) (k : ℕ) (hk : k≤(C.state i).unseen.card)
    (g : V→ℝ) (p B M b : ℝ) (hgb : ∀ z,|g z|≤b)
    (hB : ∀ x y,x≠y→codegreeOff G y x≤B) (hB0 : 0≤B)
    (hM : ((hostHits G (C.parent x0 i) S).card:ℝ)≤M)
    (H : Finset V) (hH : H⊆hostHits G (C.parent x0 i) (C.state i).unseen) :
    let x := C.parent x0 i
    let U := (C.state i).unseen
    let q : ℝ := (k:ℝ)/U.card
    let innovation := canonicalCenteredScore G g (.pop x U k hk) (some (.inl H))
    |((∑ z∈H,g z)-hostStep G p g x)-innovation|≤
      (|q-p| * degreeReal G x+q*((K:ℝ)*B+M))*b := by
  dsimp only
  let x := C.parent x0 i
  let U := (C.state i).unseen
  let q : ℝ := (k:ℝ)/U.card
  let F := hostHits G x U
  have hC : F⊆neighbors G x := fun z hz=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  have hq : 0≤q := by dsimp [q]; positivity
  have hb : 0≤b := (abs_nonneg (g x)).trans (hgb x)
  have hLoss := true_missing_candidate_cap C (subset_univ _) x0 i hi B M hB hB0 hM
  change (((neighbors G x)\F).card:ℝ)≤_ at hLoss
  simp only [canonicalCenteredScore,retainedPayload]
  rw [actual_centered_score_as_sets _ _ _ _ _ hH]
  have he : ((∑ z∈H,g z)-hostStep G p g x) -
     ((∑ z∈H,g z)-q*(∑ z∈F,g z)) = q*(∑ z∈F,g z)-p*(∑ z∈neighbors G x,g z) := by
    unfold hostStep
    ring
  change |((∑ z∈H,g z)-hostStep G p g x)-((∑ z∈H,g z)-q*(∑ z∈F,g z))|≤_
  rw [he]
  have hA := restricted_field_drift F (neighbors G x) hC g b q p (fun z _=>hgb z) hq
  apply hA.trans
  exact mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hLoss hq) _) hb

#print axioms true_pop_signed_diffusion_bias
end
end JSP960.CriticalQuery.FixedSample

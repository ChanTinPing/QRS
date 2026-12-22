module

public import TrueFourCycleEffectiveDuplicateClockProduct
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped BigOperators Classical
noncomputable section

/-- The first overlap mark is the exact lower endpoint for each
exterior chronological arm. This retains, rather than drops, the
strict order between the exterior and duplicated intervals. -/
theorem effective_proxy_append_first_overlap_window {p q : ℕ}
    (x : Fin p→ℝ) (y : Fin (q+1)→ℝ) (a b : ℝ) :
    EffectiveOrderedMarkWindow (Fin.append x y) (p+(q+1)) a b ↔
      EffectiveOrderedMarkWindow x p (y 0) b ∧
      EffectiveOrderedMarkWindow y (q+1) a b := by
  rw [effective_ordered_append_window_iff]
  constructor
  · rintro ⟨⟨hX,_⟩,hY,hXY⟩
    exact ⟨⟨hX,fun i _=>hXY i 0⟩,hY⟩
  · rintro ⟨⟨hX,hlo⟩,hY⟩
    have h0 := hY.2 (0:Fin (q+1)) (by simp)
    refine ⟨⟨hX,fun i hi=>h0.trans (hlo i hi)⟩,hY,?_⟩
    intro i j
    have hj : y j≤y 0 := by
      by_cases he : j=0
      · simp [he]
      · have hJ : j.val≠0 := fun h=>he (Fin.ext h)
        have hj' : 0<j.val := by omega
        exact (hY.1.2 (0:Fin (q+1)) j hj' j.isLt).le
    exact hj.trans_lt (hlo i i.isLt)

theorem effective_proxy_duplicate_suffix_exact_fubini {p q : ℕ}
    (μ : Fin (p+(q+1))→Measure ℝ) [∀ i,IsFiniteMeasure (μ i)]
    (P : (Fin p→ℝ)→ℝ) (Q : (Fin (q+1)→ℝ)→ℝ) (a b : ℝ) :
    let X := Measure.pi (fun i : Fin p=>μ (Fin.castAdd (q+1) i))
    let Y := Measure.pi (fun i : Fin (q+1)=>μ (Fin.natAdd p i))
    let e := effectiveSplitOrderedClock p (q+1)
    let f := fun z=>if EffectiveOrderedMarkWindow z (p+(q+1)) a b then P (e z).1*Q (e z).2 else 0
    Integrable f (Measure.pi μ) →
    (∫ z,f z ∂Measure.pi μ) =
      ∫ y,if EffectiveOrderedMarkWindow y (q+1) a b then
        Q y*(∫ x,if EffectiveOrderedMarkWindow x p (y 0) b then P x else 0 ∂X)
        else 0 ∂Y := by
  intro X Y e f hI
  have hP := effective_split_ordered_clock_preserves μ
  have hI' : Integrable (f ∘ e.symm) (X.prod Y) :=
    ((hP.symm e).integrable_comp_emb e.symm.measurableEmbedding).mpr hI
  rw [←(hP.symm e).integral_comp' f]
  change (∫ z,(f ∘ e.symm) z ∂X.prod Y)=_
  rw [integral_prod_symm _ hI']
  apply integral_congr_ae
  filter_upwards [] with y
  have h (x : Fin p→ℝ) : (f ∘ e.symm) (x,y)=
      if EffectiveOrderedMarkWindow x p (y 0) b ∧ EffectiveOrderedMarkWindow y (q+1) a b
      then P x*Q y else 0 := by
    unfold Function.comp f
    rw [e.apply_symm_apply]
    rw [show e.symm (x,y)=Fin.append x y from effective_split_ordered_clock_inverse x y]
    rw [effective_proxy_append_first_overlap_window]
    by_cases hw : EffectiveOrderedMarkWindow x p (y 0) b ∧
      EffectiveOrderedMarkWindow y (q+1) a b <;> simp [hw]
  simp_rw [h]
  by_cases hy : EffectiveOrderedMarkWindow y (q+1) a b
  · simp only [hy,and_true,ite_true]
    rw [←MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : EffectiveOrderedMarkWindow x p (y 0) b <;> simp [hx,mul_comm]
  · simp [hy]

#print axioms effective_proxy_append_first_overlap_window
#print axioms effective_proxy_duplicate_suffix_exact_fubini
end
end JSP960.TrueFourCycle

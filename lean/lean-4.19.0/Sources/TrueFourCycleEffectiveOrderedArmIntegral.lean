module

public import TrueFourCycleEffectiveArmLifetimeSteps
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset
open scoped BigOperators
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def effectiveOrderedArmMass {k : ℕ} (μ : Fin k→Measure ℝ)
    (w : Fin k→ℝ→ℝ) (a b : ℝ) : ℝ :=
  ∫ x,if EffectiveOrderedMarkWindow x k a b then ∏ i,w i (x i) else 0 ∂Measure.pi μ

theorem effective_ordered_arm_window_cons {k : ℕ} (z : ℝ) (x : Fin k→ℝ) (a b : ℝ) :
    EffectiveOrderedMarkWindow (Fin.cons z x) (k+1) a b ↔
      a<z ∧ z<b ∧ EffectiveOrderedMarkWindow x k a z := by
  unfold EffectiveOrderedMarkWindow EffectiveOrderedMarkPrefix
  constructor
  · rintro ⟨⟨hUp,hOrd⟩,hLow⟩
    refine ⟨?_,?_,⟨?_,?_⟩,?_⟩
    · simpa only [Fin.cons_zero] using hLow 0 (Fin.isLt _)
    · simpa only [Fin.cons_zero] using hUp 0 (Fin.isLt _)
    · intro i _
      simpa only [Fin.cons_succ,Fin.cons_zero] using hOrd 0 i.succ
        (by change (0:ℕ) < i.val+1; omega) (Fin.isLt _)
    · intro i j hij _
      simpa only [Fin.cons_succ] using
        hOrd i.succ j.succ (by change i.val+1<j.val+1; omega) (Fin.isLt _)
    · intro i _
      simpa only [Fin.cons_succ] using hLow i.succ (Fin.isLt _)
  · rintro ⟨h1,h2,⟨hUp,hOrd⟩,hLow⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i _
      refine Fin.cases ?_ (fun k=>?_) i
      · simpa only [Fin.cons_zero] using h2
      · simpa only [Fin.cons_succ] using (hUp k k.isLt).trans h2
    · intro i j hij _
      revert hij
      refine Fin.cases ?_ (fun j'=>?_) j
      · intro hh
        change i.val<0 at hh
        omega
      · refine Fin.cases ?_ (fun k=>?_) i
        · intro _
          simpa only [Fin.cons_succ,Fin.cons_zero] using hUp j' j'.isLt
        · intro hh
          simpa only [Fin.cons_succ] using hOrd k j' (by change k.val+1 < j'.val+1 at hh; omega) j'.isLt
    · intro i _
      refine Fin.cases ?_ (fun i=>?_) i
      · simpa only [Fin.cons_zero] using h1
      · simpa only [Fin.cons_succ] using hLow i i.isLt

theorem effective_ordered_arm_window_measurable {k : ℕ} (a b : ℝ) :
    MeasurableSet {x : Fin k→ℝ | EffectiveOrderedMarkWindow x k a b} := by
  change MeasurableSet ({x | EffectiveOrderedMarkPrefix x k b} ∩
    {x : Fin k→ℝ | ∀ i : Fin k,i.val<k→a<x i})
  apply (effective_ordered_prefix_measurable k b).inter
  have hh : {x : Fin k→ℝ | ∀ i : Fin k,i.val<k→a<x i} =
      ⋂ i : Fin k, {x : Fin k→ℝ | a<x i} := by
    ext x
    simp only [mem_ofPred_eq,Fin.isLt,true_implies,mem_iInter]
  rw [hh]
  exact MeasurableSet.iInter (fun i=>measurableSet_lt measurable_const (measurable_pi_apply i))

theorem effective_ordered_arm_mass_succ {k : ℕ}
    (μ : Fin (k+1)→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (w : Fin (k+1)→ℝ→ℝ)
    (hMeas : ∀ i,Measurable (w i)) (hB : ∀ i u,|w i u|≤1) (a b : ℝ) :
    effectiveOrderedArmMass μ w a b =
      ∫ z,if a<z ∧ z<b then w 0 z *
        effectiveOrderedArmMass (fun i=>μ i.succ) (fun i=>w i.succ) a z else 0 ∂μ 0 := by
  let M := fun x : Fin (k+1)→ℝ=> if EffectiveOrderedMarkWindow x (k+1) a b
    then ∏ i,w i (x i) else 0
  have hM : Measurable M :=
    Measurable.ite (effective_ordered_arm_window_measurable a b)
      (Finset.measurable_prod _ (fun i _=>(hMeas i).comp (measurable_pi_apply i))) measurable_const
  have hI : Integrable M (Measure.pi μ) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) hM.aestronglyMeasurable
    filter_upwards [] with x
    change ‖if EffectiveOrderedMarkWindow x (k+1) a b then ∏ i,w i (x i) else 0‖≤1
    split
    · rw [Real.norm_eq_abs,Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>hB i (x i))
    · simp
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1)=>ℝ) 0
  have hPres := measurePreserving_piFinSuccAbove μ (0 : Fin (k+1))
  rw [Fin.succAbove_zero] at hPres
  let μ' := (Measure.pi (fun i : Fin k=>μ i.succ))
  have hI' : Integrable (M ∘ e.symm) ((μ 0).prod μ') :=
    (hPres.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.mpr hI
  change (∫ x,M x ∂Measure.pi μ)=_
  rw [←(hPres.symm e).integral_comp' M]
  change (∫ x,(M ∘ e.symm) x ∂(μ 0).prod μ')=_
  rw [integral_prod _ hI']
  apply integral_congr_ae
  filter_upwards [] with z
  have hh (xs : Fin k→ℝ) : e.symm (z,xs)=Fin.cons z xs := by
    funext j
    refine Fin.cases ?_ (fun j'=>?_) j
    · rfl
    · change Fin.insertNth (α := fun _ : Fin (k+1)=>ℝ) 0 z xs j'.succ = xs j'
      simpa only [Fin.succAbove_zero] using
        (Fin.insertNth_apply_succAbove (α:=fun _ : Fin (k+1)=>ℝ) 0 z xs j')
  change (∫ xs,M (e.symm (z,xs)) ∂μ')=_
  simp_rw [hh]
  by_cases h1 : a<z ∧ z<b
  · simp only [h1,ite_true,M,effective_ordered_arm_window_cons,true_and,
      Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,effectiveOrderedArmMass]
    rw [←MeasureTheory.integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with xs
    rw [mul_ite,mul_zero]
  · have hh' (xs : Fin k→ℝ) :
        ¬EffectiveOrderedMarkWindow (Fin.cons z xs) (k+1) a b :=
      fun h=>h1 ⟨(effective_ordered_arm_window_cons z xs a b).mp h |>.1,
        (effective_ordered_arm_window_cons z xs a b).mp h |>.2.1⟩
    simp only [M,hh',ite_false,ite_eq_right h1,integral_zero]

#print axioms effective_ordered_arm_mass_succ
end
end JSP960.TrueFourCycle

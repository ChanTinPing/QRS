module

public import TrueFourCycleEffectiveOrderedPhasePayload
public import TrueFourCycleEffectiveDysonMatrixChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators Interval
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectivePhaseWordLeaf (W E : ℝ→Matrix I I ℝ) :
    (k : ℕ)→(Fin k→ℝ)→ℝ→Matrix I I ℝ
  | 0,_,b => E b
  | k+1,z,_ => W (z 0)*effectivePhaseWordLeaf W E k (fun i=>z i.succ) (z 0)

omit [DecidableEq I] in
theorem effective_phase_word_leaf_continuous (W E : ℝ→Matrix I I ℝ)
    (hW : Continuous W) (hE : Continuous E) (k : ℕ) :
    Continuous (fun z : (Fin k→ℝ)×ℝ=>effectivePhaseWordLeaf W E k z.1 z.2) := by
  induction k with
  | zero => exact hE.comp continuous_snd
  | succ k ih =>
    have hHead : Continuous (fun z : (Fin (k+1)→ℝ)×ℝ=>z.1 0) :=
      (continuous_apply 0).comp continuous_fst
    have hTail : Continuous (fun z : (Fin (k+1)→ℝ)×ℝ=>(fun i : Fin k=>z.1 i.succ)) :=
      continuous_pi (fun i=>(continuous_apply i.succ).comp continuous_fst)
    exact (hW.comp hHead).mul (ih.comp (hTail.prodMk hHead))

theorem effective_phase_payload_integrable {k : ℕ} (f : (Fin k→ℝ)→ℝ) (hf : Continuous f)
    (S a b : ℝ) :
    Integrable (fun x=>if EffectiveOrderedMarkWindow x k a b then f x else 0)
      (Measure.pi fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)) := by
  let μ := Measure.pi fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)
  let P := Set.univ.pi (fun _ : Fin k=>Icc (0:ℝ) S)
  have hInt : Integrable f μ := by
    unfold μ
    rw [←Measure.restrict_pi_pi (fun _ : Fin k=>volume) (fun _=>Icc (0:ℝ) S)]
    exact hf.continuousOn.integrableOn_compact (isCompact_univ_pi (fun _=>isCompact_Icc))
  have he : (fun x=>if EffectiveOrderedMarkWindow x k a b then f x else 0) =
      {x | EffectiveOrderedMarkWindow x k a b}.indicator f := by
    funext x
    by_cases h : EffectiveOrderedMarkWindow x k a b
    · exact (if_pos h).trans (Set.indicator_of_mem (show x ∈ {x | EffectiveOrderedMarkWindow x k a b} from h) _).symm
    · exact (if_neg h).trans (Set.indicator_of_not_mem (show x ∉ {x | EffectiveOrderedMarkWindow x k a b} from h) _).symm
  rw [he]
  exact hInt.indicator (effective_ordered_arm_window_measurable a b)

omit [DecidableEq I] in
theorem effective_phase_payload_matrix_mul {k : ℕ}
    (W : Matrix I I ℝ) (F : (Fin k→ℝ)→Matrix I I ℝ) (hF : Continuous F)
    (S a b : ℝ) (i j : I) :
    effectiveOrderedPayload (fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)) a b (fun z=>(W*F z) i j) =
      ∑ l,W i l * effectiveOrderedPayload (fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)) a b
        (fun z=>F z l j) := by
  unfold effectiveOrderedPayload
  simp_rw [←MeasureTheory.integral_const_mul]
  rw [←MeasureTheory.integral_finset_sum univ]
  · apply MeasureTheory.integral_congr_ae
    filter_upwards [] with z
    by_cases hz : EffectiveOrderedMarkWindow z k a b
    · simp [hz,Matrix.mul_apply]
    · simp [hz]
  · intro l _
    exact (effective_phase_payload_integrable _ ((continuous_apply j).comp ((continuous_apply l).comp hF))
      S a b).const_mul _

theorem effective_dyson_left_prefix_payload
    (F f : ℝ→EffectiveEucEnd I) (hF : Continuous F) (hf : Continuous f)
    (k : ℕ) {S a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤S) (i j : I) :
    let W := fun t=>effectiveOperatorMatrix (F t)
    let E := fun t=>effectiveOperatorMatrix (f t)
    effectiveOperatorMatrix (orderedLinkDyson false a F f k b) i j =
      (-1:ℝ)^k * effectiveOrderedPayload (fun _ : Fin k=>volume.restrict (Icc (0:ℝ) S)) a b
        (fun z=>effectivePhaseWordLeaf W E k z b i j) := by
  dsimp only
  let W := fun t=>effectiveOperatorMatrix (F t)
  let E := fun t=>effectiveOperatorMatrix (f t)
  have hW : Continuous W := effective_operator_matrix_continuous.comp hF
  have hE : Continuous E := effective_operator_matrix_continuous.comp hf
  induction k generalizing b i j with
  | zero =>
    simp [orderedLinkDyson,effectiveOrderedPayload,effectivePhaseWordLeaf,
      EffectiveOrderedMarkWindow,EffectiveOrderedMarkPrefix,Measure.real,Measure.pi_univ]
  | succ k ih =>
    rw [effective_ordered_dyson_matrix_recurrence false a F f hF hf k b i j]
    have hCont := (effective_phase_word_leaf_continuous W E hW hE (k+1)).comp
      (continuous_id.prodMk (show Continuous (fun _ : Fin (k+1)→ℝ => b) from continuous_const))
    have hInt := effective_phase_payload_integrable (fun z=>effectivePhaseWordLeaf W E (k+1) z b i j)
      ((continuous_apply j).comp ((continuous_apply i).comp hCont)) S a b
    rw [effective_ordered_phase_payload_cons ha hab hb _ hInt]
    rw [←intervalIntegral.integral_neg, ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hab] at hz
    simp only [Bool.false_eq_true,if_false]
    have hChart : (fun xs=>effectivePhaseWordLeaf W E (k+1) (Fin.cons z xs) b i j) =
      (fun xs=>(W z*effectivePhaseWordLeaf W E k xs z) i j) := by
      funext xs
      rfl
    rw [hChart,effective_phase_payload_matrix_mul]
    · rw [Matrix.mul_apply]
      simp_rw [ih hz.1 (hz.2.trans hb)]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l _
      change -(W z i l * ((-1:ℝ)^k * _)) = (-1:ℝ)^(k+1) * (W z i l * _)
      rw [pow_succ]
      ring
    · exact (effective_phase_word_leaf_continuous W E hW hE k).comp
        (continuous_id.prodMk continuous_const)

#print axioms effective_dyson_left_prefix_payload
end
end JSP960.TrueFourCycle

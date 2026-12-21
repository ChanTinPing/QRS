module

public import TrueFourCycleEffectiveSignedPrefixPayload
public import TrueFourCycleEffectivePhaseOrderedWord
public import TrueFourCycleEffectiveDysonSolution
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators Interval
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_phase_word_leaf_factor (W E : ℝ→Matrix I I ℝ)
    (k : ℕ) (z : Fin (k+1)→ℝ) (b : ℝ) :
    effectivePhaseWordLeaf W E (k+1) z b =
      effectivePhaseWordProduct W (k+1) z * E (z (Fin.last k)) := by
  induction k generalizing b with
  | zero =>
    have h : Fin.last 0 = (0 : Fin 1) := by decide
    simp [effectivePhaseWordLeaf,effectivePhaseWordProduct,h]
  | succ k ih =>
    rw [effectivePhaseWordLeaf,effectivePhaseWordProduct,ih,Matrix.mul_assoc,Fin.succ_last]

theorem effective_evolution_left_tail_payload
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F)
    {C : ℝ} (hC : 0≤C) (hFb : ∀ t, ‖F t‖≤C) (k : ℕ)
    {S a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤S) (i j : I) :
    let E := effectiveOrderedEvolution false a F
    effectiveOperatorMatrix (E b -
      ∑ l ∈ Finset.range (k+1), orderedLinkDyson false a F (fun _=>E a) l b) i j =
      (-1:ℝ)^(k+1) * effectiveOrderedPayload
        (fun _ : Fin (k+1)=>volume.restrict (Icc (0:ℝ) S)) a b
        (fun z=>(effectivePhaseWordProduct (fun t=>effectiveOperatorMatrix (F t)) (k+1) z *
          effectiveOperatorMatrix (E (z (Fin.last k)))) i j) := by
  dsimp only
  let E := effectiveOrderedEvolution false a F
  have hd : ∀ t, HasDerivAt E (if false then -(E t*F t) else -(F t*E t)) t :=
    effective_ordered_evolution_deriv false a F hF hC hFb
  have hc : Continuous E := continuous_iff_continuousAt.mpr fun t=>(hd t).continuousAt
  change effectiveOperatorMatrix (E b -
      ∑ l ∈ Finset.range (k+1), orderedLinkDyson false a F (fun _=>E a) l b) i j = _
  rw [show E b - (∑ l ∈ Finset.range (k+1), orderedLinkDyson false a F (fun _=>E a) l b) =
      orderedLinkDyson false a F E (k+1) b from by
    have he := ordered_link_exact_finite_tail_from_derivative false a F E hF hc hd (k+1) b
    exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))]
  rw [effective_dyson_left_prefix_payload F E hF hc (k+1) ha hab hb]
  simp_rw [effective_phase_word_leaf_factor]
  rfl

#print axioms effective_evolution_left_tail_payload
end
end JSP960.TrueFourCycle


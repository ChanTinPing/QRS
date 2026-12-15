import BookJointSurvivalDuhamel
import Mathlib.Analysis.Normed.Operator.Banach

/-! The row perturbation is genuinely an operator-norm perturbation for
the infinity norm on the finite edge resource space. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators
open MeasureTheory Set

variable {I : Type*} [Fintype I]

abbrev ResourceOp (I : Type*) [Fintype I] := (I → ℝ) →L[ℝ] (I → ℝ)

def edgeValue (loc : Edge → Option I) (v : I → ℝ) (g : Edge) : ℝ :=
  (loc g).elim 0 v

noncomputable def edgeEval (loc : Edge → Option I) (g : Edge) : (I → ℝ) →L[ℝ] ℝ :=
  (loc g).elim 0 ContinuousLinearMap.proj

omit [Fintype I] in
@[simp] theorem edgeEval_eq (loc : Edge → Option I) (g : Edge) (v : I → ℝ) :
    edgeEval loc g v = edgeValue loc v g := by
  unfold edgeValue edgeEval
  cases loc g <;> rfl

noncomputable def incidenceOp (lab : I → Edge) (loc : Edge → Option I)
    (offers : Finset Offer) (h : ℝ) : ResourceOp I :=
  ContinuousLinearMap.pi (fun i =>
    h⁻¹ • ∑ t ∈ incidence offers (lab i), ∑ g ∈ faceEdges t \ {lab i}, edgeEval loc g)

theorem incidenceOp_apply (lab : I → Edge) (loc : Edge → Option I)
    (offers : Finset Offer) (h : ℝ) (v : I → ℝ) (i : I) :
    incidenceOp lab loc offers h v i = linearRow offers h (edgeValue loc v) (lab i) := by
  simp only [incidenceOp,ContinuousLinearMap.pi_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,edgeEval_eq,linearRow,rawRow,smul_eq_mul]
  ring

theorem disabled_op_sub_norm (lab : I → Edge) (loc : Edge → Option I)
    (seed : Finset Edge) (offers : Finset Offer) (h : ℝ) (hh : 0 < h) :
    ‖incidenceOp lab loc (enabledList seed offers) h - incidenceOp lab loc offers h‖
      ≤ 2 * (seed.card : ℝ)^2 / h := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [ContinuousLinearMap.sub_apply]
  change ‖incidenceOp lab loc (enabledList seed offers) h v i -
      incidenceOp lab loc offers h v i‖ ≤ _
  rw [incidenceOp_apply,incidenceOp_apply,Real.norm_eq_abs]
  have hExt : ∀ e, |edgeValue loc v e| ≤ ‖v‖ := by
    intro e
    unfold edgeValue
    cases hloc : loc e with
    | none => simp
    | some j => simpa [← Real.norm_eq_abs] using norm_le_pi_norm v j
  convert normalized_linear_row_loss seed offers h hh (edgeValue loc v) (lab i)
    (norm_nonneg v) hExt using 1
  ring

/-- Uniform disabled semigroup stability with the actual incidence
operator and the precise row perturbation 2r²/h. -/
theorem disabled_incidence_semigroup (lab : I → Edge) (loc : Edge → Option I)
    (seed : Finset Edge) (offers : Finset Offer) (h : ℝ) (hh : 0 < h)
    (P S : ℝ) (hP : 0 ≤ P)
    (hOrig : ∀ t ∈ Icc 0 S, ‖NormedSpace.exp ℝ ((-t) • incidenceOp lab loc offers h)‖ ≤ P) :
    ∀ t ∈ Icc 0 S,
      ‖NormedSpace.exp ℝ ((-t) • incidenceOp lab loc (enabledList seed offers) h)‖ ≤
        P*Real.exp (P*S*(2 * (seed.card : ℝ)^2 / h)) := by
  let a := -incidenceOp lab loc offers h
  let b := -incidenceOp lab loc (enabledList seed offers) h
  have hNear : ‖b-a‖ ≤ 2 * (seed.card : ℝ)^2 / h := by
    have he : b-a = -(incidenceOp lab loc (enabledList seed offers) h -
        incidenceOp lab loc offers h) := by simp [a,b,sub_eq_add_neg,add_comm]
    rw [he,norm_neg]
    exact disabled_op_sub_norm lab loc seed offers h hh
  have hOld : ∀ t ∈ Icc 0 S, ‖NormedSpace.exp ℝ (t • a)‖ ≤ P := by
    intro t ht
    change ‖NormedSpace.exp ℝ (t • -incidenceOp lab loc offers h)‖ ≤ P
    rw [smul_neg,← neg_smul]
    exact hOrig t ht
  intro t ht
  have hBound := op_duhamel_semigroup_bound a b hP (by positivity) hNear hOld t ht
  change ‖NormedSpace.exp ℝ (t • -incidenceOp lab loc (enabledList seed offers) h)‖ ≤ _ at hBound
  rw [smul_neg,← neg_smul] at hBound
  exact hBound

end JSP960.BookJointSurvival


module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualFinitePhaseScale
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedPhysicalLengthReindex
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Endpoints are restored after grouping the two directed signed
matrix entries over the same actual physical mask. This specializes
the raw scale, with no root-conditioned independence assumed. -/
theorem effective_proxy_signed_phase_restore_all {V : Type*} [Fintype V]
    (I : V→Type*) [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
    (M F G A B : ∀ v,Matrix (I v) (I v) ℝ)
    (hM : ∀ v x y,0≤M v x y) (m : ∀ v,I v→ℝ)
    {u D R : ℝ}
    (hm : ∀ v x,m v x∈Set.Icc 0 (2*Real.exp (-u)))
    (hA : ∀ v x y,A v x y=(m v x*m v y)*F v x y)
    (hB : ∀ v x y,B v x y=(m v x*m v y)*G v x y)
    (hPhase : (∑ v,(effectiveOccupiedAbs (M v) (F v)+effectiveOccupiedAbs (M v) (G v)))≤
      R*D*Real.exp u) :
    (∑ v,(effectiveOccupiedAbs (M v) (A v)+effectiveOccupiedAbs (M v) (B v)))≤
      (4*R)*D*Real.exp (-u) := by
  let Q := Real.exp (-u)
  have hQ₀ : 0≤Q := Real.exp_nonneg _
  have hE : Real.exp u*Q=1 := by
    unfold Q
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hRestore (U W : ∀ v,Matrix (I v) (I v) ℝ)
      (h : ∀ v x y,U v x y=(m v x*m v y)*W v x y) (v : V) :
      effectiveOccupiedAbs (M v) (U v)≤(4*Q^2)*effectiveOccupiedAbs (M v) (W v) := by
    unfold effectiveOccupiedAbs
    rw [mul_sum]
    refine sum_le_sum fun x _=>?_
    rw [mul_sum]
    refine sum_le_sum fun y _=>?_
    rw [h v x y,abs_mul,abs_mul,abs_of_nonneg (hm v x).1,abs_of_nonneg (hm v y).1]
    have H := mul_le_mul (hm v x).2 (hm v y).2 (hm v y).1 (show 0≤2*Q by positivity)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H (abs_nonneg (W v x y)))
      (hM v x y)).trans_eq (by ring)
  calc
    _ ≤ ∑ v,((4*Q^2)*effectiveOccupiedAbs (M v) (F v)+(4*Q^2)*effectiveOccupiedAbs (M v) (G v)) :=
      sum_le_sum fun v _=>add_le_add (hRestore A F hA v) (hRestore B G hB v)
    _ = (4*Q^2)*(∑ v,(effectiveOccupiedAbs (M v) (F v)+effectiveOccupiedAbs (M v) (G v))) := by
      simp_rw [mul_sum,mul_add]
    _ ≤ (4*Q^2)*(R*D*Real.exp u) := mul_le_mul_of_nonneg_left hPhase (by positivity)
    _ = _ := by
      calc
        _ = (4*R)*D*Q*(Real.exp u*Q) := by ring
        _ = _ := by rw [hE,mul_one]

#print axioms effective_proxy_signed_phase_restore_all
end
end JSP960.TrueFourCycle

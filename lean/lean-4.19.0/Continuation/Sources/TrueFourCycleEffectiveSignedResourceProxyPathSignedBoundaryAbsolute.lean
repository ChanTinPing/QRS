module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedBoundaryFiniteEntry
public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryLongSubset
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open scoped Classical BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- In the two empty-arm sectors the signed phase entry is bounded
by its positive one-arm counterpart. A reversed endpoint contributes
the same occupied total only because the physical mask is symmetric,
not because the chronological kernel were symmetric. -/
theorem effective_proxy_signed_boundary_absolute
    (M : Matrix I I ℝ) (hM : ∀ x y,0≤M x y) (hSym : ∀ x y,M x y=M y x)
    (J : Finset ℕ) (B : ℕ→Matrix I I ℝ)
    (hB : ∀ p∈J,∀ x y,0≤B p x y)
    {D u R : ℝ} (_hD : 0≤D)
    (m : I→ℝ) (hm : ∀ x,m x∈Icc 0 (2*Real.exp (-u)))
    (hMain : effectiveOccupiedAbs M (∑ p∈J,B p)≤R*D*Real.exp u) :
    let L := fun x y=>(m x*m y)*(∑ p∈J,(-1:ℝ)^(p+1)*B p x y)
    let R' := fun x y=>(m x*m y)*(∑ p∈J,(-1:ℝ)^(p+1)*B p y x)
    effectiveOccupiedAbs M (L+R')≤(8*R)*D*Real.exp (-u) := by
  intro L R'
  let F : Matrix I I ℝ := ∑ p∈J,B p
  let Q := Real.exp (-u)
  have hQ : 0≤Q := Real.exp_nonneg _
  have hE : Real.exp u*Q=1 := by unfold Q;rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hL (x y : I) : |L x y|≤(4*Q^2)*F x y := by
    unfold L F
    rw [abs_mul,abs_mul,abs_of_nonneg (hm x).1,abs_of_nonneg (hm y).1]
    have H : |∑ p∈J,(-1:ℝ)^(p+1)*B p x y|≤∑ p∈J,B p x y := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp=>?_ )
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (hB p hp x y),le_refl]
    rw [Matrix.sum_apply]
    have hm' := mul_le_mul (hm x).2 (hm y).2 (hm y).1
      (show 0≤2*Q by positivity)
    exact (mul_le_mul hm' H (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hR (x y : I) : |R' x y|≤(4*Q^2)*F y x := by
    have he : R' x y=L y x := by unfold R' L;rw [mul_comm (m x) (m y)]
    rw [he]
    exact hL y x
  have hF (x y : I) : 0≤F x y := by
    unfold F
    simp only [Matrix.sum_apply]
    exact sum_nonneg fun p hp=>hB p hp x y
  have hFlip : (∑ x,∑ y,M x y*F y x) = ∑ x,∑ y,M x y*F x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _=>sum_congr rfl fun y _=>by rw [hSym y x]
  calc
    _ ≤ ∑ x,∑ y,M x y*((4*Q^2)*F x y+(4*Q^2)*F y x) := by
      unfold effectiveOccupiedAbs
      refine sum_le_sum fun x _=>sum_le_sum fun y _=>?_ 
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        (add_le_add (hL x y) (hR x y))) (hM x y)
    _ = (8*Q^2)*effectiveOccupiedAbs M F := by
      unfold effectiveOccupiedAbs
      have hFactor (x y : I) :
          M x y*((4*Q^2)*F x y+(4*Q^2)*F y x)=
            (4*Q^2)*(M x y*F x y)+(4*Q^2)*(M x y*F y x) := by ring
      simp_rw [hFactor,sum_add_distrib,←mul_sum,hFlip,abs_of_nonneg (hF _ _)]
      ring
    _ ≤ (8*Q^2)*(R*D*Real.exp u) := mul_le_mul_of_nonneg_left hMain (by positivity)
    _ = _ := by
      calc
        _ = (8*R)*D*Q*(Real.exp u*Q) := by ring
        _ = _ := by rw [hE,mul_one]

#print axioms effective_proxy_signed_boundary_absolute
end
end JSP960.TrueFourCycle

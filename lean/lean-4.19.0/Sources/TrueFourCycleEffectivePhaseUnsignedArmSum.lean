module

public import TrueFourCycleEffectivePhaseOrderedWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Finset Set Filter
open scoped BigOperators Topology
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectivePositivePhaseArmSum (W : ℝ→Matrix I I ℝ) (S : ℝ) (K : ℕ) : Matrix I I ℝ :=
  ∑ k∈Finset.range K,effectiveEntryIntegral (effectiveOrderedPhaseMeasure k S) (effectivePhaseWordProduct W k)

theorem effective_phase_pos_arm_sum_exponential (W : ℝ→Matrix I I ℝ) (hW : Continuous W)
    {C S : ℝ} (hC : 0≤C) (hS : 0≤S)
    (hW₁ : ∀ t i,rowAbs (W t) i≤C) (hW₂ : ∀ t j,columnAbs (W t) j≤C)
    (K : ℕ) :
    (∀ i,rowAbs (effectivePositivePhaseArmSum W S K) i≤Real.exp (C*S)) ∧
      ∀ j,columnAbs (effectivePositivePhaseArmSum W S K) j≤Real.exp (C*S) := by
  let f := fun k=>effectiveEntryIntegral (effectiveOrderedPhaseMeasure k S) (effectivePhaseWordProduct W k)
  have hExp : ∑ k∈Finset.range K,(C*S)^k/(k.factorial:ℝ)≤Real.exp (C*S) := by
    have h := effective_rectangular_genfun_factorial (Finset.range K) ({0} : Finset ℕ)
      (B:=1) (mul_nonneg hC hS) (show (0:ℝ)≤0 from le_rfl) (by norm_num)
    simpa [effectiveFactorialLengthWeight,Finset.sum_product] using h
  have hBound (k : ℕ) := effective_phase_ordered_word_factorial W hW hC hS hW₁ hW₂ k
  constructor
  · intro i
    unfold rowAbs effectivePositivePhaseArmSum
    simp only [Matrix.sum_apply]
    calc
      _ ≤ ∑ j,∑ k∈Finset.range K, |f k i j| :=
        Finset.sum_le_sum (fun j _=>Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ k∈Finset.range K,rowAbs (f k) i := Finset.sum_comm
      _ ≤ _ := (Finset.sum_le_sum (fun k _=>(hBound k).1 i)).trans hExp
  · intro j
    unfold columnAbs effectivePositivePhaseArmSum
    simp only [Matrix.sum_apply]
    calc
      _ ≤ ∑ i,∑ k∈Finset.range K, |f k i j| :=
        Finset.sum_le_sum (fun i _=>Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ k∈Finset.range K,columnAbs (f k) j := Finset.sum_comm
      _ ≤ _ := (Finset.sum_le_sum (fun k _=>(hBound k).2 j)).trans hExp

theorem effective_phase_pos_arm_small_error (W : ℝ→Matrix I I ℝ) (hW : Continuous W)
    {δ S : ℝ} (hδ : 0≤δ) (hS : 0≤S) (hTiny : δ*S≤Real.log 2)
    (hW₁ : ∀ t i,rowAbs (W t) i≤1+δ) (hW₂ : ∀ t j,columnAbs (W t) j≤1+δ)
    (K : ℕ) :
    (∀ i,rowAbs (effectivePositivePhaseArmSum W S K) i≤2*Real.exp S) ∧
      ∀ j,columnAbs (effectivePositivePhaseArmSum W S K) j≤2*Real.exp S := by
  have h := effective_phase_pos_arm_sum_exponential W hW (by positivity : 0≤1+δ) hS hW₁ hW₂ K
  have hEval : Real.exp ((1+δ)*S)≤2*Real.exp S := by
    rw [add_mul,one_mul,Real.exp_add,mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact (Real.exp_le_exp.mpr hTiny).trans_eq (Real.exp_log (by norm_num))
  exact ⟨fun i=>(h.1 i).trans hEval,fun j=>(h.2 j).trans hEval⟩

#print axioms effective_phase_pos_arm_small_error
end
end JSP960.TrueFourCycle

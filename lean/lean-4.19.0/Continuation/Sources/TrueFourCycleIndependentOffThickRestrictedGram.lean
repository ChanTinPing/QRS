module

public import TrueFourCyclePrefixSignedGradientPower
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle
open scoped Classical BigOperators
noncomputable section

/-- A symmetric compressed row ℓ¹ bound controls its quadratic form.
This finite proof uses no generic operator bound on the full graph. -/
theorem off_thick_symm_finite_quadratic_row
    {I : Type*} [Fintype I] (B : Matrix I I ℝ) (R : Finset I)
    (hSym : B.transpose=B) (c : ℝ) (x : I→ℝ)
    (hRow : ∀ i∈R, (∑ j∈R,|B i j|)≤c) :
    (∑ i∈R,∑ j∈R,x i*B i j*x j) ≤ c*(∑ i∈R,(x i)^2) := by
  let F (i j : I) := |B i j| * (x i)^2
  have hSwap (i j : I) : |B i j|=|B j i| := by
    exact congrArg abs (congrFun (congrFun hSym j) i)
  calc
    _ ≤ ∑ i∈R,∑ j∈R,(F i j+F j i)/2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have hxy : 2*(|x i| * |x j|)≤(x i)^2+(x j)^2 := by
        nlinarith only [sq_nonneg (|x i|-|x j|),sq_abs (x i),sq_abs (x j)]
      have h := mul_le_mul_of_nonneg_left hxy (abs_nonneg (B i j))
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul]
      unfold F
      rw [←hSwap i j]
      nlinarith only [h]
    _ = ∑ i∈R,∑ j∈R,F i j := by
      simp_rw [←Finset.sum_div,Finset.sum_add_distrib]
      have hF : (∑ i∈R,∑ j∈R,F j i)=(∑ i∈R,∑ j∈R,F i j) := Finset.sum_comm
      rw [hF]
      ring
    _ ≤ _ := by
      unfold F
      simp_rw [←Finset.sum_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_right (hRow i hi) (sq_nonneg _))

/-- Restrict W³ to a single occupied row. This is the central
deterministic estimate that turns a rough full square trace into the
thick-window signed gradient budget. -/
theorem off_thick_restricted_cubic_column
    {I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℝ) (hW : W.transpose=W)
    (R : Finset I) (c : ℝ) (hc : 0≤c) (u : I)
    (hRow : ∀ i∈R, (∑ j∈R,|(W^2) i j|)≤c) :
    (∑ i∈R,((W^3) i u)^2)≤c*(∑ i,((W^2) i u)^2) := by
  let x (i : I) := if i∈R then (W^3) i u else 0
  let y (i : I) := (W^2) i u
  let D : ℝ := ∑ i∈R,((W^3) i u)^2
  have hD : 0≤D := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hX : (∑ i∈R,(x i)^2)=D := by
    apply sum_congr rfl
    intro i hi
    simp [x,hi]
  have hSym₂ : (W^2).transpose=W^2 := by rw [Matrix.transpose_pow,hW]
  have hSwap (i j : I) : W i j=W j i := congrFun (congrFun hW j) i
  have hCubic (i : I) : (∑ j,W i j*y j)=(W^3) i u := by
    change _=(W^(2+1)) i u
    rw [pow_succ',Matrix.mul_apply]
  have hFilter : (Finset.univ.filter (fun i : I=>i∈R))=R := by ext i; simp
  have hMask (g : I→ℝ) : (∑ i∈R,g i)=∑ i,if i∈R then g i else 0 := by
    calc
      _ = ∑ i∈Finset.univ.filter (fun i : I=>i∈R),g i := by rw [hFilter]
      _ = _ := by rw [Finset.sum_filter]
  have hInner : (∑ i,(W *ᵥ x) i*y i)=D := by
    unfold Matrix.mulVec dotProduct
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, x j*(∑ i,W j i*y i) := by
        apply sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        rw [hSwap i j]
        ring
      _ = _ := by
        simp_rw [hCubic]
        unfold D
        rw [hMask]
        apply sum_congr rfl
        intro i _
        by_cases hi : i∈R <;> simp [x,hi,pow_two]
  have hSq :
      (∑ k,((W *ᵥ x) k)^2)=(∑ i∈R,∑ j∈R,x i*(W^2) i j*x j) := by
    unfold Matrix.mulVec dotProduct
    simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i,∑ j,x i*(W^2) i j*x j := by
        apply sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply sum_congr rfl
        intro j _
        rw [pow_two,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
        apply sum_congr rfl
        intro k _
        rw [hSwap i k]
        ring
      _ = _ := by
        simp_rw [hMask]
        apply sum_congr rfl
        intro i _
        by_cases hi : i∈R
        · rw [ite_eq_left hi]
          apply sum_congr rfl
          intro j _
          by_cases hj : j∈R <;> simp [hj,x,pow_two]
        · simp [hi,x]
  have hGram : (∑ i,((W *ᵥ x) i)^2)≤c*D := by
    rw [hSq,←hX]
    exact off_thick_symm_finite_quadratic_row (W^2) R hSym₂ c x hRow
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I) (W *ᵥ x) y
  change D≤_
  by_cases hD0 : D=0
  · rw [hD0]; positivity
  · have hDp : 0<D := lt_of_le_of_ne hD (Ne.symm hD0)
    rw [hInner] at hCS
    have hT := hCS.trans (mul_le_mul_of_nonneg_right hGram (show 0≤∑ i,(y i)^2 by positivity))
    change D≤c*(∑ i,(y i)^2)
    apply (mul_le_mul_iff_left₀ hDp).mp
    calc
       D*D=D^2 := by ring
       _ ≤ (c*D)*(∑ i,(y i)^2) := hT
       _ = _ := by ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

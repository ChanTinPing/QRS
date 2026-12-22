module

public import TrueFourCycleIndependentOffThickRestrictedGram
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle
open scoped Classical BigOperators
noncomputable section

/-- Preserve occupied directions in the outer sum. The size of the
paired index bank is ∑ deg, not the ambient number of pairs. -/
theorem off_thick_restricted_cubic_global
    {I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℝ) (hW : W.transpose=W)
    (R : I→Finset I) (c : ℝ) (hc : 0≤c)
    (hRow : ∀ u i, i∈R u → (∑ j∈R u,|(W^2) i j|)≤c) :
    (∑ u,∑ i∈R u, |(W^3) i u|)^2 ≤
      (∑ u,((R u).card:ℝ))*c*(∑ u,∑ i,((W^2) i u)^2) := by
  let T := (univ : Finset I).sigma R
  let x (p : Σ _ : I,I) := |(W^3) p.2 p.1|
  have hC := Finset.sum_mul_sq_le_sq_mul_sq T x (fun _=>(1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul] at hC
  have hCount : (T.card:ℝ)=∑ u,((R u).card:ℝ) := by
    unfold T
    rw [Finset.card_sigma,Nat.cast_sum]
  have hX : (∑ p∈T,x p)=∑ u,∑ i∈R u,|(W^3) i u| := by
    unfold T x
    rw [Finset.sum_sigma]
  have hX2 : (∑ p∈T,(x p)^2)=∑ u,∑ i∈R u,((W^3) i u)^2 := by
    unfold T x
    rw [Finset.sum_sigma]
    simp only [sq_abs]
  rw [hX,hX2,hCount] at hC
  let size : ℝ := ∑ u, ((R u).card : ℝ)
  let energy (u : I) : ℝ := ∑ i, ((W^2) i u)^2
  have hSize : 0 ≤ size := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hColumns : (∑ u, ∑ i ∈ R u, ((W^3) i u)^2) ≤ ∑ u, c * energy u :=
    sum_le_sum fun u _ => off_thick_restricted_cubic_column W hW (R u) c hc u (hRow u)
  calc
    _ ≤ (∑ u, ∑ i ∈ R u, ((W^3) i u)^2) * size := hC
    _ ≤ (∑ u, c * energy u) * size := mul_le_mul_of_nonneg_right hColumns hSize
    _ = (c * ∑ u, energy u) * size := congrArg (fun a : ℝ => a * size) (mul_sum ..).symm
    _ = size * c * (∑ u, energy u) :=
      (mul_comm _ size).trans (mul_assoc size c _).symm

/-- The compressed W² row can use its actual occupied cardinal and the
offdiagonal cancellation. Diagonal terms are billed exactly once. -/
theorem off_thick_restricted_square_row_cap
    {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℝ) (R : Finset I) (d k e : ℝ)
    (hR : (R.card:ℝ)≤d) (hk : 0≤k) (he : 0≤e)
    (hDiag : ∀ i,|B i i|≤k) (hOff : ∀ i j,i≠j→|B i j|≤e) (i : I) :
    (∑ j∈R,|B i j|)≤k+d*e := by
  have hOne : (∑ j∈R,(if i=j then k else 0))≤k := by
    rw [←Finset.sum_filter]
    have hC : (R.filter (fun j=>i=j)).card≤1 :=
      Finset.card_le_one.mpr (by intro u hu v hv; exact (mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
    rw [Finset.sum_const,nsmul_eq_mul]
    calc
      _ ≤ (1 : ℝ) * k := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hk
      _ = k := one_mul k
  calc
    _ ≤ ∑ j∈R,((if i=j then k else 0)+e) := by
      apply sum_le_sum
      intro j _
      by_cases h : i=j
      · subst j
        simp only [eq_self,ite_true]
        exact (hDiag i).trans (le_add_of_nonneg_right he)
      · simpa only [ite_eq_right h,zero_add] using hOff i j h
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add hOne (mul_le_mul_of_nonneg_right hR he)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

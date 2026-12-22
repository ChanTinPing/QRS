module

public import CriticalQueryTrueResidualForestRelativeJanson
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
open scoped Classical
noncomputable section
variable {I : Type*} [DecidableEq I]

omit [DecidableEq I] in
theorem forest_absence_product_exponential (S : Finset I) (p : I→ℝ)
    (hp1 : ∀ i∈S,p i<1) :
    let μ := ∑ i∈S,p i
    let D := ∑ i∈S,(p i)^2/(1-p i)
    Real.exp (-μ-D)≤∏ i∈S,(1-p i) ∧
      (∏ i∈S,(1-p i))≤Real.exp (-μ) := by
  have hu (i : I) (_h : i∈S) : 1-p i≤Real.exp (-p i) := by
    simpa only [add_comm,sub_eq_add_neg] using Real.add_one_le_exp (-p i)
  have hl (i : I) (hi : i∈S) : Real.exp (-p i-(p i)^2/(1-p i))≤1-p i := by
    have hd : 0<1-p i := sub_pos.mpr (hp1 i hi)
    have H := Real.add_one_le_exp (p i/(1-p i))
    have he : p i/(1-p i)+1=1/(1-p i) := by field_simp [hd.ne']; ring
    rw [he] at H
    have hE : -p i-(p i)^2/(1-p i)= -(p i/(1-p i)) := by field_simp [hd.ne']; ring
    rw [hE,Real.exp_neg,inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    exact (div_le_iff₀ hd).mp H |>.trans_eq (mul_comm _ _)
  have e (f : I→ℝ) : (∏ i∈S,Real.exp (f i))=Real.exp (∑ i∈S,f i) := (Real.exp_sum _ _).symm
  dsimp only
  constructor
  · rw [←sum_neg_distrib,←sum_sub_distrib,←e]
    exact prod_le_prod₀ (fun _ _=>Real.exp_nonneg _) hl
  · rw [←sum_neg_distrib,←e]
    exact prod_le_prod₀ (fun i hi=>sub_nonneg.mpr (hp1 i hi).le) hu

#print axioms forest_absence_product_exponential
end
end JSP960.CriticalQuery.FixedSample

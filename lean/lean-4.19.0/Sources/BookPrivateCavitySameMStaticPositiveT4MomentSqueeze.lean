module

public import BookPrivateCavitySameMStaticPositiveT4ChooseMean
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.PrefixMixture
noncomputable section

theorem t4_mean_square_le {Ω : Type*} (D : OutcomeLaw Ω) (f : Ω→ℝ) :
    (mean D f)^2≤mean D (fun o=>(f o)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq D.outcomes (fun o=>Real.sqrt (D.weight o))
     (fun o=>Real.sqrt (D.weight o)*f o)
  have ha : (∑ o∈D.outcomes,Real.sqrt (D.weight o)*(Real.sqrt (D.weight o)*f o))=mean D f := by
    unfold mean
    apply sum_congr rfl
    intro o ho
    rw [←mul_assoc,←pow_two,Real.sq_sqrt (D.weight_nonneg o ho)]
  have hb : (∑ o∈D.outcomes,(Real.sqrt (D.weight o))^2)=1 := by
    rw [←D.total]
    exact sum_congr rfl (fun o ho=>Real.sq_sqrt (D.weight_nonneg o ho))
  have hc : (∑ o∈D.outcomes,(Real.sqrt (D.weight o)*f o)^2)=mean D (fun o=>(f o)^2) := by
    unfold mean
    apply sum_congr rfl
    intro o ho
    rw [mul_pow,Real.sq_sqrt (D.weight_nonneg o ho)]
  rwa [ha,hb,hc,one_mul] at h

theorem t4_first_from_second_fourth {Ω : Type*} (D : OutcomeLaw Ω) (f : Ω→ℝ)
    (h0 : ∀ o∈D.outcomes,0≤f o) (δ : ℝ)
    (h2 : 1-δ≤mean D (fun o=>(f o)^2)) (h4 : mean D (fun o=>(f o)^4)≤1+δ) :
    (mean D f-1)^2≤3*δ := by
  have hCS := t4_mean_square_le D (fun o=>f o-1)
  have hEq : mean D (fun o=>f o-1)=mean D f-1 := by
    unfold mean
    simp only [mul_sub,mul_one,sum_sub_distrib,D.total]
  rw [hEq] at hCS
  apply hCS.trans
  have hDiff : mean D (fun o=>(f o-1)^2)≤mean D (fun o=>((f o)^2-1)^2) := by
    unfold mean
    refine sum_le_sum fun o ho=>mul_le_mul_of_nonneg_left ?_ (D.weight_nonneg o ho)
    calc
      _ = (f o-1)^2*1 := by ring
      _ ≤ (f o-1)^2*(f o+1)^2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [h0 o ho]) (sq_nonneg _)
      _ = _ := by ring
  refine hDiff.trans ?_
  have hMom : mean D (fun o=>((f o)^2-1)^2)
      =mean D (fun o=>(f o)^4)-2*mean D (fun o=>(f o)^2)+1 := by
    unfold mean
    conv_rhs =>
      arg 2
      rw [←D.total]
    rw [mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun o _=>by ring)
  rw [hMom]
  linarith

theorem t4_fourth_choose_polynomial (x : ℕ) :
    (x:ℝ)^4 = x+14*(x.choose 2:ℝ)+36*(x.choose 3:ℝ)+24*(x.choose 4:ℝ) := by
  rw [Nat.cast_choose_two, Nat.cast_choose_eq_descPochhammer_div ℝ x 3,
    Nat.cast_choose_eq_descPochhammer_div ℝ x 4]
  norm_num [descPochhammer_succ_eval]
  ring
end
end JSP960.BookPrivateCavity.SameM

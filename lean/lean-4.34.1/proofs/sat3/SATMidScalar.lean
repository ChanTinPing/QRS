module

public import SATMidWeights
public import SATMidPrices
public import SATMidSchur
public import SATNullSchurThreeInterpolation
@[expose] public section

/-! Link the two certified univariate Schur comparisons to the actual
symmetric operator on the full moment lattice. -/

noncomputable section
namespace Response.SATSign.Middle
open SAT MeasureTheory Finset
attribute [local instance] arm_prob

def Test₂ : Prop := ∀ p ∈ Set.Icc (0:ℝ) 1,
  nullSchurTwoCostOf (fun y => nullSchurTwoResponse (1-y)) p ≤ nullSchurTwoP p

def Test₃ : Prop := ∀ q ∈ Set.Icc (0:ℝ) 1, nullSchurThreeResponse q ≤ 0.277

private theorem term₂ (p : Param) (i : Fin 11) :
    (∫ u, plan₂.rateCard 2 price₂ p i u ∂nullPriorArms) =
      4/(1-p.val) * ((if (plan₂.site i).val = 1 then 1 else
        (1-p.val)/(1-(plan₂.site i).val*p.val)) *
          nullSchurTwoResponse (1-(plan₂.site i).val*p.val)) := by
  simp only [Mix.rateCard,Nat.sub_self,pow_zero,one_mul,(response_two _).2]
  have h : (if (plan₂.site i).val = 1 then (1:ℝ) else
      (1-p.val)/(1-(plan₂.site i).val*p.val)) = (1-p.val)/(1-(plan₂.site i).val*p.val) := by
    split
    · rename_i he
      rw [he,one_mul,div_self (residue p).1.ne']
    · rfl
  rw [h]
  simp only [shrink]
  rw [← mul_assoc,← mul_div_assoc,div_mul_cancel₀ _ (residue p).1.ne']

theorem schur₂ (h : Test₂) : plan₂.Schur 2 price₂ := by
  refine ⟨price₂_one,fun p i => (response_two _).1.const_mul _,fun p => ?_⟩
  have hp := (residue p).1
  have he : plan₂.bill (plan₂.rateCard 2 price₂ p) = 4/(1-p.val)/0.9999 *
      nullSchurTwoCostOf (fun y => nullSchurTwoResponse (1-y)) p.val := by
    rw [Mix.bill]
    simp_rw [term₂]
    change _ = 4/(1-p.val)/0.9999 * (12.80036 *
      (∑ i : Fin 11, plan₂.w i*(if (plan₂.site i).val=1 then 1 else
        (1-p.val)/(1-(plan₂.site i).val*p.val))*nullSchurTwoResponse (1-(plan₂.site i).val*p.val)))
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    unfold gain
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left (h p.val ⟨p.property.1,p.property.2.le⟩)
    (by positivity : 0 ≤ 4/(1-p.val)/0.9999)).trans_eq
  rw [nullSchurTwoP_eq,price₂]
  ring

private theorem term₃ (h : Test₃) (p : Param) (i : Fin 3) :
    (∫ u, plan₃.rateCard 3 price₃ p i u ∂nullPriorArms) ≤
      (plan₃.site i).val * (4/(1-(plan₃.site i).val*p.val)^3*0.277)
    := by
  simp only [Mix.rateCard,show 3-2=1 by decide,pow_one,integral_const_mul,(response_three _).2]
  have hp := (residue (shrink (plan₃.site i) p)).1
  apply mul_le_mul_of_nonneg_left _ (plan₃.site i).property.1
  exact mul_le_mul_of_nonneg_left (h _ (Set.Ioc_subset_Icc_self
    (residue (shrink (plan₃.site i) p)))) (div_nonneg (by norm_num) (pow_nonneg hp.le _))

theorem schur₃ (h : Test₃) : plan₃.Schur 3 price₃ := by
  refine ⟨price₃_one,fun p i => (response_three _).1.const_mul _,fun p => ?_⟩
  have hp := (residue p).1
  have hs := nullSchurThree_scalar (Set.Ioc_subset_Icc_self (residue p))
  rw [Mix.bill]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (term₃ h p i) (plan₃.nonneg i)) gain_pos.le).trans ?_
  have he : gain * (∑ i, plan₃.w i *
      ((plan₃.site i).val * (4/(1-(plan₃.site i).val*p.val)^3*0.277))) =
      4/(1-p.val)^3/0.9999 * nullSchurOrderThree (1-p.val) := by
    simp only [plan₃,weight₃,site₃,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
      Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,one_mul,gain,nullSchurOrderThree]
    rw [show 1-94/100*p.val=(6+94*(1-p.val))/100 by ring,
      show 1-52/100*p.val=(48+52*(1-p.val))/100 by ring]
    generalize 1-p.val = q at hp ⊢
    field_simp
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4/(1-p.val)^3/0.9999)).trans_eq
  rw [price₃]
  ring

end Response.SATSign.Middle

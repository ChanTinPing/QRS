module

public import SATMidMix
public import SATNullFiniteRows
@[expose] public section

/-! Compare exact real dilation moments with the downward-rounded count
weights. The complementary mixture has one power already in its secant. -/

noncomputable section
namespace Response.SATSign.Middle
open Finset

def spec (i : Fin 11) : ℤ × ℤ := nullSpectralAtoms.getD i.val (0,0)

private theorem spec_ok (i : Fin 11) :
    0 ≤ (spec i).1 ∧ (spec i).1 ≤ 1000 ∧ 0 ≤ (spec i).2 := by
  fin_cases i <;> decide +kernel

private def site₂ (i : Fin 11) : Factor :=
  ⟨((spec i).1:ℝ)/1000,div_nonneg (by exact_mod_cast (spec_ok i).1) (by norm_num),
    (div_le_one (by norm_num)).mpr (by exact_mod_cast (spec_ok i).2.1)⟩

private def weight₂ (i : Fin 11) := ((spec i).2:ℝ)/10^8

private theorem w₂_nn (i : Fin 11) : 0 ≤ weight₂ i :=
  div_nonneg (by exact_mod_cast (spec_ok i).2.2) (by positivity)

def plan₂ : Mix 11 where
  site := site₂
  w := weight₂
  nonneg := w₂_nn
  upper := by
    have h : (∑ i : Fin 11, (spec i).2) ≤ (10:ℤ)^8 := by decide +kernel
    unfold weight₂
    rw [← Finset.sum_div,div_le_one (by positivity)]
    exact_mod_cast h
  lower k := by
    apply le_trans _ (single_le_sum
      (f := fun i => weight₂ i * (site₂ i).val^k)
      (fun i _ => mul_nonneg (w₂_nn i) (pow_nonneg (site₂ i).property.1 _)) (mem_univ 10))
    have h : spec 10 = (1000,1411201) := by decide +kernel
    norm_num [site₂,weight₂,h]

def site₃ : Fin 3 → Factor :=
  ![⟨1,by norm_num,le_rfl⟩,⟨94/100,by norm_num,by norm_num⟩,⟨52/100,by norm_num,by norm_num⟩]

def weight₃ : Fin 3 → ℝ := ![69/1000,109/1000/(94/100),62/1000/(52/100)]

private theorem w₃_nn (i : Fin 3) : 0 ≤ weight₃ i := by
  fin_cases i <;> norm_num [weight₃]

def plan₃ : Mix 3 where
  site := site₃
  w := weight₃
  nonneg := w₃_nn
  upper := by norm_num [Fin.sum_univ_succ,weight₃]
  lower k := by
    apply le_trans _ (single_le_sum
      (f := fun i => weight₃ i * (site₃ i).val^k)
      (fun i _ => mul_nonneg (w₃_nn i) (pow_nonneg (site₃ i).property.1 _)) (mem_univ 0))
    norm_num [site₃,weight₃]

private theorem round_down (a b : ℤ) (hb : 0 < b) : ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem level₂ (k : ℕ) :
    (nullL2Units (k+2):ℝ)/nullVarianceScale ≤ plan₂.level k := by
  have h : nullSpectralAtoms = List.ofFn spec := by decide +kernel
  change (((nullSpectralAtoms.map fun p =>
    100*p.2*p.1^(k+2-2)/1000^(k+2-2)).sum : ℤ) : ℝ)/nullVarianceScale ≤
      ∑ i, weight₂ i * (site₂ i).val^k
  rw [h,List.map_ofFn,List.sum_ofFn,Int.cast_sum,Finset.sum_div]
  apply sum_le_sum
  intro i _
  simp only [Function.comp_apply,Nat.add_sub_cancel]
  apply (div_le_div_of_nonneg_right
    (round_down _ _ (by positivity : (0:ℤ) < 1000^k))
    (by norm_num [nullVarianceScale] : (0:ℝ) ≤ nullVarianceScale)).trans_eq
  simp only [weight₂,site₂,nullVarianceScale]
  push_cast
  rw [div_pow]
  ring

private theorem lower₃ (a : ℝ) (ha : a ∈ Set.Ioc (0:ℝ) 1) (c : ℝ) (hc : 0 ≤ c) (k : ℕ) :
    c*a^(k+2-3) ≤ c/a*a^k := by
  cases k with
  | zero =>
    simp only [show 0+2-3=0 by decide,pow_zero,mul_one]
    exact (le_div_iff₀ ha.1).mpr (mul_le_of_le_one_right hc ha.2)
  | succ k =>
    rw [show k+1+2-3=k by omega,pow_succ]
    exact le_of_eq (by field_simp [ha.1.ne'])

theorem level₃ (k : ℕ) :
    (nullL3Units (k+2):ℝ)/nullVarianceScale ≤ plan₃.level k := by
  let j := k+2-3
  have h₁ := round_down (1090000000*94^j) (100^j) (by positivity)
  have h₂ := round_down (620000000*52^j) (100^j) (by positivity)
  unfold nullL3Units
  rw [Int.cast_add,Int.cast_add]
  apply (div_le_div_of_nonneg_right (add_le_add (add_le_add le_rfl h₁) h₂)
    (by norm_num [nullVarianceScale] : (0:ℝ) ≤ nullVarianceScale)).trans
  have ha := lower₃ (94/100) (by norm_num) (109/1000) (by norm_num) k
  have hb := lower₃ (52/100) (by norm_num) (62/1000) (by norm_num) k
  unfold j nullVarianceScale
  push_cast
  simp only [plan₃,Mix.level,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    weight₃,site₃,Matrix.cons_val_zero,Matrix.cons_val_succ,one_pow,mul_one,add_zero]
  simp only [div_pow,mul_div_assoc,show k+2-3=k-1 by omega] at ha hb ⊢
  linarith only [ha,hb]

end Response.SATSign.Middle

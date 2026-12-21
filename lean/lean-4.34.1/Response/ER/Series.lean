module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay

theorem series {r M : ℕ} (hr : 0 < r) (hm : r ≤ M) :
    ∑ u ∈ Ico r M, (u:ℝ)^(-(83:ℝ)/80) ≤ 28 * (r:ℝ)^(-(3:ℝ)/80) := by
  let f (x : ℝ) := x^(-(83:ℝ)/80)
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hM : (r:ℝ) ≤ M := by exact_mod_cast hm
  have ha : AntitoneOn f (Set.Icc (r:ℝ) M) := by
    intro a h b _ hab
    exact Real.rpow_le_rpow_of_nonpos (by linarith [h.1]) hab (by norm_num)
  have hi := ha.sum_le_integral_Ico hm
  have h0 : (0:ℝ) ∉ Set.uIcc (r:ℝ) M := by
    rw [Set.uIcc_of_le hM]
    exact fun h => by linarith [h.1]
  unfold f at hi
  rw [integral_rpow (Or.inr ⟨by norm_num,h0⟩),
    show -(83:ℝ)/80+1 = -3/80 by norm_num] at hi
  have ht := sum_Ico_sub (fun i : ℕ => (i:ℝ)^(-(83:ℝ)/80)) hm
  rw [sum_sub_distrib] at ht
  have hn : (r:ℝ)^(-(83:ℝ)/80) ≤ (r:ℝ)^(-(3:ℝ)/80) :=
    Real.rpow_le_rpow_of_exponent_le hr' (by norm_num)
  linarith only [hi,ht,hn,show 0 ≤ (M:ℝ)^(-(3:ℝ)/80) by positivity,
    show 0 ≤ (M:ℝ)^(-(83:ℝ)/80) by positivity,show 0 ≤ (r:ℝ)^(-(3:ℝ)/80) by positivity]

theorem heads (j : ℕ) :
    ∑ i ∈ range j, ((i:ℝ)+1)^(-(80:ℝ)/83) ≤ 28 * (j:ℝ)^((3:ℝ)/83) := by
  cases j with
  | zero => simp [Real.zero_rpow (by norm_num : (3:ℝ)/83 ≠ 0)]
  | succ j =>
    let f (x : ℝ) := x^(-(80:ℝ)/83)
    have ha : AntitoneOn f (Set.Icc ((1:ℕ):ℝ) (↑(j+1:ℕ):ℝ)) := by
      intro a h b _ hab
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) h.1) hab (by norm_num)
    have hi := ha.sum_le_integral_Ico (Nat.succ_pos j)
    unfold f at hi
    rw [integral_rpow (Or.inl (by norm_num)),show -(80:ℝ)/83+1 = 3/83 by norm_num] at hi
    rw [← Nat.Ico_zero_eq_range,← sum_Ico_consecutive _ (show 0 ≤ 1 by decide) (Nat.succ_pos j)]
    simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one,Real.one_rpow,Nat.zero_add] at hi ⊢
    norm_num
    linarith [show 0 ≤ ((j:ℝ)+1)^((3:ℝ)/83) by positivity]
end Response.ER.Delay

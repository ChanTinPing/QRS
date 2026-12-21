module

public import Response.Regular.StarLaw
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular
variable {I C : Type} [DecidableEq I] [Fintype I] [DecidableEq C] [Fintype C]

theorem coordinate_weight (w : C → ℝ) (nn : ∀ c, 0 ≤ w c)
    (D : I → Finset C) (W : (I → C) → ℝ)
    (cap : ∀ x, W x ≤ ∏ i, w (x i))
    (P : (I → C) → Prop) (h : ∀ x, P x → ∀ i, x i ∈ D i) :
    (∑ x : I → C, if P x then W x else 0) ≤ ∏ i, ∑ c ∈ D i, w c := by
  have e (i) : (∑ c ∈ D i, w c) = ∑ c, if c ∈ D i then w c else 0 := by
    rw [← sum_filter, show univ.filter (· ∈ D i) = D i by ext; simp]
  simp_rw [e]
  rw [Fintype.prod_sum (κ:=fun _ : I => C) (fun i c => if c ∈ D i then w c else 0)]
  refine sum_le_sum fun x _ => ?_
  split
  next g => simpa only [h x g,↓reduceIte] using cap x
  next => exact prod_nonneg fun i _ => by split <;> first | apply nn | exact le_rfl

def inputMenu (a b : C) (D : Finset I) (c : I → C) (i : I) : Finset (Option C) :=
  if i ∈ D then {none, some (c i)} else univ \ {some a,some b}

omit [Fintype I] in
theorem input_menu_mass {a b : C} (h : a ≠ b) (D : Finset I) (c : I → C)
    (p : ℝ) (i : I) :
    (∑ z ∈ inputMenu a b D c i, plantedLetter C p z) =
    if i ∈ D then 1 - Fintype.card C*p + p else 1 - 2*p := by
  unfold inputMenu
  split
  · rw [sum_pair (by simp)]
    rfl
  · rw [sum_sdiff_eq_sub (subset_univ _),letter_unit,sum_pair (by simpa using h)]
    simp only [plantedLetter,two_mul]

theorem input_menu_bound {a b : C} (h : a ≠ b) (D : Finset I) (c : I → C)
    {p R : ℝ} (q : 0 ≤ 1 - 2*p) 
    (u : 0 ≤ 1 - Fintype.card C*p + p) (cap : 1 - Fintype.card C*p + p ≤ (1-2*p)*R) :
    (∏ i, ∑ z ∈ inputMenu a b D c i, plantedLetter C p z)
      ≤ (1-2*p)^Fintype.card I * R^D.card := by
  calc
    _ ≤ ∏ i, (1-2*p) * (if i ∈ D then R else 1) := by
      refine prod_le_prod₀ ?_ ?_
      · intro i _
        rw [input_menu_mass h]
        split <;> assumption
      · intro i _
        rw [input_menu_mass h]
        split
        · exact cap
        · rw [mul_one]
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ,← prod_filter,
        show univ.filter (· ∈ D) = D by ext; simp,prod_const]

variable {d : ℕ}
theorem prescribed_star {a b : C} (h : a ≠ b) (D : Finset (Fin d)) (c : Fin d → C)
    {p R B : ℝ} (hp : 0 ≤ p) (u : 0 ≤ 1 - Fintype.card C*p)
    (q : 0 ≤ 1 - 2*p) (hz : 0 < Z p (Fintype.card C) d)
    (cap : 1 - Fintype.card C*p + p ≤ (1-2*p)*R)
    (site : (1-2*p)^d / Z p (Fintype.card C) d ≤ B) (hr : 0 ≤ R) :
    (∑ x : Fin d → Option C, if ∀ i, x i ∈ inputMenu a b D c i then starLaw p x else 0) ≤
      B * R^D.card := by
  let P := fun x : Fin d → Option C => ∀ i, x i ∈ inputMenu a b D c i
  let z := Z p (Fintype.card C) d
  have nn (o : Option C) : 0 ≤ plantedLetter C p o := by cases o <;> assumption
  have le (x : Fin d → Option C) :
      starLaw p x * z ≤ ∏ i, plantedLetter C p (x i) := by
    unfold starLaw z
    rw [div_mul_cancel₀ _ hz.ne']
    split
    · exact le_rfl
    · exact prod_nonneg fun i _ => nn _
  apply le_of_mul_le_mul_right _ hz
  have t := (coordinate_weight _ nn (inputMenu a b D c) _ le P (fun x g => g)).trans
    (input_menu_bound h D c q (add_nonneg u hp) cap)
  rw [Fintype.card_fin] at t
  rw [sum_mul]
  simp only [ite_mul,zero_mul]
  unfold P z at t
  rw [mul_right_comm B]
  refine le_trans ?_ (t.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hz).mp site) (pow_nonneg hr _)))
  refine sum_le_sum fun x _ => ?_
  by_cases g : ∀ i, x i ∈ inputMenu a b D c i <;> simp [g]

end Response.Regular

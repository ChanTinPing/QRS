module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# One marked coordinate among conditionally independent completions

All arrays here are unnormalised; they need not be nonnegative.
-/
open scoped Classical
open Finset
noncomputable section
namespace Response.QRS.Transfer

variable {A : Type} [Fintype A] {r : ℕ}

def full (a : A → ℝ) (u : Fin r → A) : ℝ := ∏ j, a (u j)

def mark (i : Fin r) (a b : A → ℝ) (u : Fin r → A) : ℝ :=
  ∏ j, if j = i then a (u j) else b (u j)

theorem inner_prod (a b : Fin r → A → ℝ) :
    (∑ u : Fin r → A, (∏ j, a j (u j)) * ∏ j, b j (u j)) =
      ∏ j, ∑ x, a j x * b j x := by
  simp only [← prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem inner_full (r : ℕ) (a b : A → ℝ) :
    (∑ u : Fin r → A, full a u * full b u) = (∑ x, a x * b x)^r := by
  simpa only [full,prod_const,card_univ,Fintype.card_fin] using
    inner_prod (r:=r) (fun _ => a) (fun _ => b)

theorem inner_mark (i : Fin r) (a b c : A → ℝ) :
    (∑ u, mark i a b u * full c u) = (∑ x, a x*c x) * (∑ x, b x*c x)^(r-1) := by
  have h := inner_prod (r:=r) (fun j x => if j = i then a x else b x) (fun _ => c)
  unfold mark full
  rw [h,← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp
  · rw [show r - 1 = (univ.erase i).card by simp,← prod_const]
    refine prod_congr rfl fun j hj => ?_
    simp only [(mem_erase.mp hj).1,ite_false]

theorem inner_two (i j : Fin r) (a b : A → ℝ)
    (ha : ∑ x, a x * a x = 1) (hb : ∑ x, b x * b x = 1) :
    (∑ u, mark i a b u * mark j a b u) =
      if i = j then 1 else (∑ x, a x * b x)^2 := by
  have h := inner_prod (r:=r) (fun k x => if k = i then a x else b x)
    (fun k x => if k = j then a x else b x)
  unfold mark
  rw [h]
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    subst j
    apply prod_eq_one
    intro k _
    by_cases hk : k = i <;> simp [hk,ha,hb]
  rw [ite_eq_right hij,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩)]
  have e : (∑ x, b x * a x) = ∑ x, a x * b x := by simp only [mul_comm]
  rw [prod_eq_one (s:=(univ.erase i).erase j)]
  · simp [hij,Ne.symm hij,e,pow_two]
  · intro k hk
    simp only [(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1,ite_false,hb]


def picked (r : ℕ) (a b : A → ℝ) (u : Fin r → A) := ∑ i, mark i a b u

theorem picked_full (r : ℕ) (a b c : A → ℝ) :
    (∑ u, picked r a b u * full c u) =
      r * ((∑ x, a x*c x) * (∑ x, b x*c x)^(r-1)) := by
  conv_lhs => simp only [picked,sum_mul]
  rw [sum_comm]
  simp only [inner_mark,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem picked_sq (r : ℕ) (a b : A → ℝ)
    (ha : ∑ x, a x * a x = 1) (hb : ∑ x, b x * b x = 1) :
    (∑ u, picked r a b u * picked r a b u) =
      r * (1 + ((r:ℝ)-1) * (∑ x, a x * b x)^2) := by
  have q (i : Fin r) : (∑ j : Fin r, ∑ u, mark i a b u * mark j a b u) =
      1 + ((r:ℝ)-1) * (∑ x, a x * b x)^2 := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have hr : 1 ≤ r := Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)
    have he : ∀ j ∈ univ.erase i, (∑ u, mark i a b u * mark j a b u) = (∑ x, a x*b x)^2 :=
      fun j hj => (inner_two i j a b ha hb).trans (ite_eq_right (Ne.symm (mem_erase.mp hj).1))
    rw [inner_two i i a b ha hb,sum_congr rfl he]
    simp only [ite_true,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin,Nat.cast_sub hr,Nat.cast_one]
  conv_lhs => simp only [picked,sum_mul]; simp only [mul_sum]
  rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  simp only [q,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem power_linear (r : ℕ) {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    1 - z^r ≤ r*(1-z) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith only [ih,mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hz hu (n:=r))) (sub_nonneg.mpr hu)]

theorem power_quadratic (r : ℕ) {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    2*(1 - z^r - r*(1-z)*z^(r-1)) ≤ r*((r:ℝ)-1)*(1-z)^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    cases r with
    | zero => simp
    | succ n =>
      simp only [Nat.cast_succ,Nat.succ_sub_one,pow_succ] at ih ⊢
      have h := mul_le_mul_of_nonneg_left (pow_le_one₀ hz hu (n:=n))
        (show 0 ≤ 2*((n:ℝ)+1)*(1-z)^2 by positivity)
      linarith only [h,ih]

def rem (r : ℕ) (a b : A → ℝ) (u : Fin r → A) : ℝ :=
  full a u + (r-1:ℝ) * full b u - picked r a b u

theorem squared_rem (r : ℕ) (a b : A → ℝ)
    (ha : ∑ x, a x*a x = 1) (hb : ∑ x, b x*b x = 1)
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) (he : ∑ x, a x*b x = z) :
    (∑ u, rem r a b u ^ 2) ≤ 2*(r*(1-z))^2 := by
  have e : (∑ x, b x*a x) = z := by simpa only [mul_comm] using he
  have p (u : Fin r → A) : rem r a b u^2 =
      full a u * full a u + (r-1:ℝ)^2 * (full b u * full b u) +
      picked r a b u * picked r a b u + (2*((r:ℝ)-1)) * (full a u * full b u) -
      2 * (picked r a b u * full a u) -
      (2*((r:ℝ)-1)) * (picked r a b u * full b u) := by unfold rem; ring
  simp only [p,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [inner_full,inner_full,picked_sq _ _ _ ha hb,inner_full,picked_full,picked_full]
  simp only [ha,hb,e,he,one_pow]
  have rr : (r:ℝ)*z*z^(r-1) = (r:ℝ)*z^r := by
    cases r with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one,pow_succ]; ring
  linarith only [rr,power_quadratic r hz hu, mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sq_nonneg (1-z))]

end Response.QRS.Transfer

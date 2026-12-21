module

public import ERPortSwap
@[expose] public section

/-! Independent continuation costs for an empirical pool. The mass
estimate pays one additive error per alphabet symbol and never uses
a positive minimum mass on the alphabet. -/
noncomputable section
namespace Response.ERLower.PortPool
open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical

variable {m : ℕ} {A : Type} (tag : Slots m → A)
    (rev : A → A) (sib : Slots m → Finset (Slots m))
    (ok : Slots m → Slots m → Prop)

def capacity (D : ℕ) := ∀ f : Slots m → ℝ, (∀ x, 0 ≤ f x) →
  (∑ x, ∑ y ∈ sib x, f y) ≤ D * ∑ x, f x

theorem capacity_of_sym {D : ℕ} (swap : ∀ x y, x ∈ sib y ↔ y ∈ sib x)
    (bound : ∀ x, (sib x).card ≤ D) : capacity sib D := by
  intro f nn
  calc
    _ = ∑ y, ∑ _x ∈ sib y, f y := by
      have h (x) : sib x = univ.filter (fun y => y ∈ sib x) := by ext; simp
      simp only [show ∀ x, (∑ y ∈ sib x, f y) = ∑ y, if y ∈ sib x then f y else 0 from
          fun x => by rw [← sum_filter,← h],
        show ∀ y, (∑ _x ∈ sib y, f y) = ∑ x, if x ∈ sib y then f y else 0 from
          fun y => by rw [← sum_filter,← h]]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => if_congr (swap y x) rfl rfl
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro y _
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound y)) (nn y)

def value (f : Slots m → ℝ) (x y : Slots m) :=
  if ok x y then ∑ u ∈ sib y, f u else 0

def step (c : ℝ) (f : Slots m → ℝ) (x : Slots m) :=
  (c + ∑ y ∈ pool tag (rev (tag x)), value sib ok f x y) /
    ((pool tag (tag x)).card:ℝ)

def power (c : ℝ) : ℕ → Slots m → ℝ
  | 0 => fun _ => 1
  | r+1 => step tag rev sib ok c (power c r)

theorem value_nonneg {f : Slots m → ℝ} (nn : ∀ x, 0 ≤ f x) (x y : Slots m) :
    0 ≤ value sib ok f x y := by
  unfold value
  split
  · exact sum_nonneg fun u _ => nn u
  · exact le_rfl

theorem value_add (f g : Slots m → ℝ) (x y : Slots m) :
    value sib ok (fun u => f u + g u) x y = value sib ok f x y + value sib ok g x y := by
  by_cases a : ok x y <;> simp [value,a,sum_add_distrib]

theorem power_nonneg {c : ℝ} (hc : 0 ≤ c) (r : ℕ) (x : Slots m) :
    0 ≤ power tag rev sib ok c r x := by
  induction r generalizing x with
  | zero => simp [power]
  | succ r ih =>
    exact div_nonneg (add_nonneg hc
      (sum_nonneg fun y _ => value_nonneg sib ok ih x y)) (Nat.cast_nonneg _)

theorem power_monotone {c : ℝ} (hc : 0 ≤ c) (r : ℕ) (x : Slots m) :
    power tag rev sib ok 0 r x ≤ power tag rev sib ok c r x := by
  induction r generalizing x with
  | zero => exact le_rfl
  | succ r ih =>
    rw [power,power,step,step]
    refine div_le_div_of_nonneg_right (add_le_add hc (sum_le_sum fun y _ => ?_)) (by positivity)
    by_cases h : ok x y
    · simp only [value,h,↓reduceIte]
      exact sum_le_sum fun u _ => ih u
    simp [value,h]

theorem pool_pos (x : Slots m) : 0 < ((pool tag (tag x)).card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

theorem step_sum [Fintype A] (hr : Function.Involutive rev)
    {D : ℕ} (deg : capacity sib D) {c : ℝ} (hc : 0 ≤ c)
    {f : Slots m → ℝ} (nn : ∀ x, 0 ≤ f x) :
    (∑ x, step tag rev sib ok c f x) ≤ Fintype.card A * c + D * ∑ x, f x := by
  have slice (a : A) : (∑ x ∈ pool tag a, step tag rev sib ok c f x) ≤
      c + ∑ y ∈ pool tag (rev a), ∑ u ∈ sib y, f u := by
    let b := c + ∑ y ∈ pool tag (rev a), ∑ u ∈ sib y, f u
    have le : 0 ≤ b := add_nonneg hc (sum_nonneg fun _ _ => sum_nonneg fun y _ => nn y)
    refine (sum_le_sum (g:=fun _ => b / ((pool tag a).card:ℝ)) fun x hx => ?_).trans ?_
    · rw [step,(mem_filter.mp hx).2]
      refine div_le_div_of_nonneg_right (add_le_add le_rfl
        (sum_le_sum fun y _ => ?_)) (by positivity)
      unfold value
      split
      · exact le_rfl
      · exact sum_nonneg fun u _ => nn u
    rw [sum_const,nsmul_eq_mul]
    by_cases h : (pool tag a).card = 0
    · simpa only [h,Nat.cast_zero,zero_mul] using le
    exact (mul_div_cancel₀ _ (by exact_mod_cast h : ((pool tag a).card:ℝ) ≠ 0)).le
  have regroup (g : Slots m → ℝ) : ∑ a, ∑ x ∈ pool tag a, g x = ∑ x, g x :=
    sum_fiberwise_of_maps_to (g:=tag) (fun _ _ => mem_univ _) _
  rw [← regroup]
  refine (sum_le_sum fun a _ => slice a).trans ?_
  have perm : (∑ x, ∑ y ∈ pool tag (rev x), ∑ u ∈ sib y, f u) = ∑ y, ∑ u ∈ sib y, f u :=
    (Equiv.sum_comp hr.toPerm (fun a => ∑ y ∈ pool tag a, ∑ u ∈ sib y, f u)).trans
      (regroup (fun y => ∑ u ∈ sib y, f u))
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,perm]
  exact add_le_add le_rfl (deg f nn)

def growth (D : ℕ) : ℕ → ℝ
  | 0 => 0
  | r+1 => 1 + D * growth D r

theorem power_sum [Fintype A] (hr : Function.Involutive rev)
    {D : ℕ} (deg : capacity sib D) {c : ℝ} (hc : 0 ≤ c) (r : ℕ) :
    (∑ x, power tag rev sib ok c r x) ≤ (∑ x, power tag rev sib ok 0 r x) +
      (Fintype.card A:ℝ) * c * growth D r := by
  induction r with
  | zero => simp [power,growth]
  | succ r ih =>
    let f := power tag rev sib ok 0 r
    let g := power tag rev sib ok c r
    let d := fun x => g x - f x
    have nn (x) : 0 ≤ d x := sub_nonneg.mpr (power_monotone tag rev sib ok hc r x)
    have add (x) : step tag rev sib ok c g x = step tag rev sib ok 0 f x +
        step tag rev sib ok c d x := by
      have e : g = fun u => f u + d u := by funext u; unfold d; ring
      rw [e,step,step,step]
      simp only [value_add,sum_add_distrib]
      ring
    change (∑ x, step tag rev sib ok c g x) ≤ (∑ x, step tag rev sib ok 0 f x) + _
    simp_rw [add]
    rw [sum_add_distrib,growth]
    refine add_le_add le_rfl ((step_sum tag rev sib ok hr deg hc nn).trans ?_)
    have b : (∑ x, d x) ≤ (Fintype.card A:ℝ) * c * growth D r := by
      unfold d
      rw [sum_sub_distrib]
      exact sub_le_iff_le_add'.mpr ih
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg D))).trans_eq ?_
    ring

#print axioms power_sum
end Response.ERLower.PortPool

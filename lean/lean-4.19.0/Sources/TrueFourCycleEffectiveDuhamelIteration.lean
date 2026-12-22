module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators

/-- The Duhamel operator already contains the flat backward flow, so
its iterates perturb by R only. This is not an expansion in P+R. -/
def effectiveDuhamelIterate {A : Type*} [AddCommMonoid A]
    (L : A →+ A) (f : A) : ℕ → A
  | 0 => f
  | j+1 => L (effectiveDuhamelIterate L f j)

theorem effective_duhamel_iterate_add {A : Type*} [AddCommMonoid A]
    (L : A →+ A) (f g : A) (j : ℕ) :
    effectiveDuhamelIterate L (f+g) j =
      effectiveDuhamelIterate L f j + effectiveDuhamelIterate L g j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [effectiveDuhamelIterate,ih,map_add]

theorem effective_duhamel_iterate_apply {A : Type*} [AddCommMonoid A]
    (L : A →+ A) (f : A) (j : ℕ) :
    effectiveDuhamelIterate L (L f) j = effectiveDuhamelIterate L f (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [effectiveDuhamelIterate,ih]

theorem effective_duhamel_finite_perturbation {A : Type*} [AddCommMonoid A]
    (L : A →+ A) (f e : A) (he : e=f+L e) (j : ℕ) :
    e = (∑ k ∈ Finset.range j, effectiveDuhamelIterate L f k) +
      effectiveDuhamelIterate L e j := by
  have hs (k : ℕ) : effectiveDuhamelIterate L e k =
      effectiveDuhamelIterate L f k + effectiveDuhamelIterate L e (k+1) := by
    have hh := congrArg (fun x =>effectiveDuhamelIterate L x k) he
    change effectiveDuhamelIterate L e k = effectiveDuhamelIterate L (f+L e) k at hh
    rw [effective_duhamel_iterate_add,effective_duhamel_iterate_apply] at hh
    exact hh
  induction j with
  | zero => simp [effectiveDuhamelIterate]
  | succ j ih =>
    calc
      e = (∑ k ∈ Finset.range j, effectiveDuhamelIterate L f k) +
          effectiveDuhamelIterate L e j := ih
      _ = _ := by nth_rw 1 [hs j]; rw [Finset.sum_range_succ,add_assoc]

/-- Low-order Duhamel terms pay the row norm directly. Only the
remainder converts the Euclidean operator norm to one row norm. -/
theorem effective_duhamel_mixed_norm_budget {A : Type*} [AddCommMonoid A]
    (L : A →+ A) (f e : A) (he : e=f+L e) (j : ℕ)
    (ρ τ : A→ℝ) {a b K : ℝ} (ha : 0≤a) (hb : 0≤b) (hK : 0≤K)
    (hρ0 : ρ 0≤0) (hρadd : ∀ x y, ρ (x+y)≤ρ x+ρ y)
    (hρ : ∀ x, ρ (L x)≤a*ρ x) (hτ : ∀ x, τ (L x)≤b*τ x)
    (hConv : ∀ x, ρ x≤K*τ x) :
    ρ e ≤ (∑ k∈Finset.range j, a^k*ρ f) + K*b^j*τ e := by
  have hsmall (k : ℕ) : ρ (effectiveDuhamelIterate L f k)≤a^k*ρ f := by
    induction k with
    | zero => simp [effectiveDuhamelIterate]
    | succ k ih =>
      exact (hρ _).trans ((mul_le_mul_of_nonneg_left ih ha).trans_eq
        (by rw [pow_succ]; ring))
  have hrest (k : ℕ) : τ (effectiveDuhamelIterate L e k)≤b^k*τ e := by
    induction k with
    | zero => simp [effectiveDuhamelIterate]
    | succ k ih =>
      exact (hτ _).trans ((mul_le_mul_of_nonneg_left ih hb).trans_eq
        (by rw [pow_succ]; ring))
  have hsum (s : Finset ℕ) :
      ρ (∑ k∈s, effectiveDuhamelIterate L f k)≤∑ k∈s, a^k*ρ f := by
    induction s using Finset.induction_on with
    | empty => simpa using hρ0
    | insert k s hk ih =>
      rw [Finset.sum_insert hk,Finset.sum_insert hk]
      exact (hρadd _ _).trans (add_le_add (hsmall k) ih)
  calc
    ρ e ≤ ρ (∑ k∈Finset.range j, effectiveDuhamelIterate L f k) +
        ρ (effectiveDuhamelIterate L e j) :=
      (congrArg ρ (effective_duhamel_finite_perturbation L f e he j)).le.trans
        (hρadd _ _)
    _ ≤ (∑ k∈Finset.range j, a^k*ρ f)+K*(b^j*τ e) :=
      add_le_add (hsum _) ((hConv _).trans (mul_le_mul_of_nonneg_left (hrest _) hK))
    _ = _ := by ring

#print axioms effective_duhamel_mixed_norm_budget
#print axioms effective_duhamel_finite_perturbation
end JSP960.TrueFourCycle

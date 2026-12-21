module

public import Response.ER.ProbeLaw
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER.Delay

structure Step (X : Type) where
  L : (X → ℝ) →ₗ[ℝ] (X → ℝ)
  mono : Monotone L
  total : L 1 = 1

variable {X : Type} (T : Step X)
abbrev Op (X : Type) := Module.End ℝ (X → ℝ)
def weight (p : ℝ) : Op X := T.L + p • (LinearMap.id : Op X)
@[simp] theorem weight_zero : weight T 0 = T.L := by simp [weight]

theorem iterate_mono {p : ℝ} (hp : 0 ≤ p) (n : ℕ) : Monotone ((weight T p)^n) := by
  induction n with
  | zero => intro f g h; simpa using h
  | succ n ih =>
    intro f g h x
    rw [pow_succ']
    exact add_le_add (T.mono (ih h) x) (mul_le_mul_of_nonneg_left (ih h x) hp)

theorem plain_mono (n : ℕ) : Monotone ((T.L : Op X)^n) := by
  simpa using iterate_mono T (le_refl (0:ℝ)) n

theorem total (p : ℝ) (n : ℕ) :
    (weight T p ^ n) 1 = ((1+p)^n) • (1 : X → ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',_root_.mul_apply_eq_comp,ih,map_smul,pow_succ]
    have ht : weight T p 1 = (1+p) • (1 : X → ℝ) := by
      simp [weight,T.total,add_smul]
    rw [ht,mul_smul]

theorem upper {p : ℝ} (hp : 0 ≤ p) {f : X → ℝ} (hf : f ≤ 1) (n : ℕ) (x : X) :
    (weight T p ^ n) f x ≤ (1+p)^n := by
  have h := iterate_mono T hp n hf x
  simpa only [total,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using h

theorem lower {p : ℝ} (hp : 0 ≤ p) {f : X → ℝ} (hf : 0 ≤ f) (n : ℕ) (x : X) :
    0 ≤ (weight T p ^ n) f x := by
  simpa using iterate_mono T hp n hf x

/-- The constant is exact. No normalization of the weighted operator is needed. -/
theorem weighted {p : ℝ} (hp : 0 ≤ p) {f : X → ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1)
    (M : ℕ) (x : X) :
    ∑ m ∈ range M, (weight T p ^ m) (f - T.L f) x ≤ (1+p)^M := by
  have h (n : ℕ) : ∑ m ∈ range n, (weight T p ^ m) (f - T.L f) x +
      (weight T p ^ n) f x ≤ (1+p)^n := by
    induction n with
    | zero => simpa using hf' x
    | succ n ih =>
      rw [sum_range_succ,pow_succ (weight T p),_root_.mul_apply_eq_comp,pow_succ]
      have he : weight T p f = T.L f + p • f := rfl
      rw [he,map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (upper T hp hf' n x) hp]
  exact (le_add_of_nonneg_right (lower T hp hf M x)).trans (h M)

theorem unweighted {f : X → ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1)
    (u M : ℕ) (x : X) :
    ∑ m ∈ range M, ((T.L : Op X)^m) (f - ((T.L : Op X)^u) f) x ≤ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    let g := ((T.L : Op X)^u) f
    have h0 : 0 ≤ g := by simpa [g] using plain_mono T u hf
    have h1 : g ≤ 1 := fun y => by simpa [g] using upper T le_rfl hf' u y
    have h : ∑ m ∈ range M, ((T.L : Op X)^m) (g - T.L g) x ≤ 1 := by
      simpa using weighted T le_rfl h0 h1 M x
    rw [pow_succ',_root_.mul_apply_eq_comp,show f - T.L (((T.L : Op X)^u) f) =
      (f-g)+(g-T.L g) by simp [g],Nat.cast_add,Nat.cast_one]
    simp only [map_add,Pi.add_apply,sum_add_distrib]
    exact add_le_add ih h
end Response.ER.Delay

module

public import SATDotNorthPack
@[expose] public section

/-! A single mixed moment, read without a term-by-term binomial
convolution. No carries: bound the total binomial mass before packing. -/
namespace Response.SATSign.Middle.NorthFinite.Pack
open Finset

def pairCoeff {s t : ℕ} (a : Fin (s+1) → ℕ) (b : Fin (t+1) → ℕ)
    (i : Fin (s+t+1)) : ℕ :=
  ∑ h, ∑ j, if h.val + j.val = i.val then a h * b j else 0

theorem pair_apply {s t : ℕ} (a : Fin (s+1) → ℕ) (b : Fin (t+1) → ℕ)
    (f : Fin (s+t+1) → ℕ) :
    ∑ i, pairCoeff a b i * f i =
      ∑ h, ∑ j, a h * b j * f ⟨h.val+j.val,by omega⟩ := by
  simp only [pairCoeff,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  let v : Fin (s+t+1) := ⟨h.val+j.val, by omega⟩
  rw [sum_eq_single v]
  · simp [v]
  · intro i _ hi
    have hn : h.val + j.val ≠ i.val := fun h' => hi (Fin.ext h'.symm)
    rw [ite_eq_right hn,zero_mul]
  · intro hv
    exact False.elim (hv (mem_univ v))

theorem pair_mul {s t : ℕ} (a : Fin (s+1) → ℕ) (b : Fin (t+1) → ℕ) (B : ℕ) :
    forward B (pairCoeff a b) = forward B a * forward B b := by
  unfold forward
  rw [pair_apply,sum_mul]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [pow_add]
  ring

theorem pair_le {s t : ℕ} (a : Fin (s+1) → ℕ) (b : Fin (t+1) → ℕ)
    (i : Fin (s+t+1)) : pairCoeff a b i ≤ (∑ h,a h) * (∑ j,b j) := by
  unfold pairCoeff
  rw [sum_mul]
  apply sum_le_sum
  intro h _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  split <;> omega

theorem triple_read {s t B K L : ℕ} (a : Fin (s+1) → ℕ) (b : Fin (t+1) → ℕ)
    (f : Fin (s+t+1) → ℕ) (hp : 0 < B)
    (ha : (∑ h,a h) * (∑ j,b j) ≤ K) (hf : ∀ i, f i ≤ L)
    (hB : (s+t+1)^2 * (K*L) < B) :
    digit B (forward B a * forward B b * reverse B f) (s+t) =
      ∑ h, ∑ j, a h * b j * f ⟨h.val+j.val,by omega⟩ := by
  rw [←pair_mul,middle_digit_dot hp (pairCoeff a b) f
        (fun i j => Nat.mul_le_mul ((pair_le a b i).trans ha) (hf j)) hB,
        pair_apply]

set_option exponentiation.threshold 1200
set_option maxRecDepth 4096
theorem triple_640 {s t : ℕ} (a : Fin (s+1) → ℕ) (b : Fin (t+1) → ℕ)
    (f : Fin (s+t+1) → ℕ)
    (hs : s + t ≤ 122) (ha : (∑ h,a h) * (∑ j,b j) ≤ 2^248)
    (hf : ∀ i, f i ≤ 2^372) :
    digit (2^640) (forward (2^640) a * forward (2^640) b * reverse (2^640) f) (s+t) =
      ∑ h, ∑ j, a h * b j * f ⟨h.val+j.val,by omega⟩ := by
  refine triple_read _ _ _ (by decide +kernel) ha hf ?_
  have h : s+t+1 ≤ 123 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2))
    (by decide +kernel : (123:ℕ)^2*(2^248*2^372) < 2^640)

#print axioms triple_640
end Response.SATSign.Middle.NorthFinite.Pack

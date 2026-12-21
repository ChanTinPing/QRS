module

public import Response.Zigzag.Model
public import Mathlib.Algebra.BigOperators.Field
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Restore

variable {A I : Type}

/-- From a weight strictly greater than C, find a single exactly typed
menu with weight at least C divided by the number of possible types. -/
theorem enough_one_type (S : Finset A) (B : Finset I) (tag : A → I)
    (hB : B.Nonempty) (hT : ∀ x ∈ S, tag x ∈ B) (w : A → ℝ) {C : ℝ}
    (hC : C < ∑ x ∈ S, w x) :
    ∃ i ∈ B, C/(B.card : ℝ) ≤ ∑ x ∈ S.filter (fun x => tag x = i), w x := by
  classical
  by_contra! h
  have hB' : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hB)
  have hsum : (∑ x ∈ S, w x) ≤ ∑ _i ∈ B, C/(B.card : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (t := B) (g := tag) hT]
    exact sum_le_sum fun i hi => (h i hi).le
  rw [sum_const,nsmul_eq_mul,mul_comm,div_mul_cancel₀ _ hB'.ne'] at hsum
  exact hC.not_ge hsum

#print axioms enough_one_type
end Response.Zigzag.Restore



open Finset
noncomputable section
namespace Response.Zigzag.Restore

variable {I : Type} [Fintype I]

/-- Round every non-leading class count down. Allocate the entire resulting
size and class-count discrepancy to the two adjacent leading sizes. The
loss at the top is at most c times the number of other sizes, without
needing a lattice approximation to the tilted size distribution. -/
theorem round_two_adjacent (c k x : ℤ) (w : I → ℤ) (A : I → ℝ)
    (p q : ℝ) (hc : 1 ≤ c) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ c-1)
    (hp : 0 ≤ p) (hq : (c:ℝ)*(Fintype.card I:ℝ) ≤ q)
    (hK : (∑ i, A i) + p + q = k)
    (hX : (∑ i, (w i:ℝ)*A i) + (c-1:ℤ)*p + c*q = x) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧
      (∑ i, ⌊A i⌋) + u + v = k ∧
      (∑ i, w i * ⌊A i⌋) + (c-1)*u + c*v = x ∧
      p ≤ (u:ℝ) ∧ (v:ℝ) ≤ q ∧
      (u:ℝ) ≤ p+(c:ℝ)*(Fintype.card I:ℝ) ∧
      q-(c:ℝ)*(Fintype.card I:ℝ) ≤ (v:ℝ) := by
  classical
  let K := k-∑ i, ⌊A i⌋
  let X := x-∑ i, w i*⌊A i⌋
  let u := c*K-X
  let v := X-(c-1)*K
  let d (i : I) := A i - (⌊A i⌋ : ℤ)
  have hd (i : I) : 0 ≤ d i ∧ d i ≤ 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one (A i)]⟩
  have hKr : (K:ℝ) = p+q+∑ i, d i := by
    simp only [K,d,Int.cast_sub,Int.cast_sum,sum_sub_distrib]
    linarith
  have hXr : (X:ℝ) = (c-1:ℤ)*p+c*q+∑ i, (w i:ℝ)*d i := by
    rw [Int.cast_sub] at hX
    simp only [X,d,Int.cast_sub,Int.cast_sum,Int.cast_mul,mul_sub,sum_sub_distrib]
    linarith
  have hu : (u:ℝ) = p + ∑ i, ((c:ℝ)-w i)*d i := by
    simp only [u,Int.cast_sub,Int.cast_mul,hKr,hXr,sub_mul,sum_sub_distrib,mul_add,mul_sum,Int.cast_one]
    ring
  have hv : (v:ℝ) = q - ∑ i, ((c:ℝ)-1-w i)*d i := by
    simp only [v,Int.cast_sub,Int.cast_mul,hKr,hXr,sub_mul,sum_sub_distrib,mul_add,mul_sum,Int.cast_one]
    ring
  have hcn : 0 ≤ (c:ℝ) := by exact_mod_cast (show 0 ≤ c by omega)
  have hs (j : ℝ) (hj : j = 0 ∨ j = 1) :
      0 ≤ ∑ i, ((c:ℝ)-j-w i)*d i ∧
      (∑ i, ((c:ℝ)-j-w i)*d i) ≤ (c:ℝ)*(Fintype.card I:ℝ) := by
    have hj0 : 0 ≤ j := by rcases hj with rfl|rfl <;> norm_num
    have hj1 : j ≤ 1 := by rcases hj with rfl|rfl <;> norm_num
    have hpt (i : I) : 0 ≤ (c:ℝ)-j-w i ∧ (c:ℝ)-j-w i ≤ c := by
      have hw0 : 0 ≤ (w i : ℝ) := by exact_mod_cast (hw i).1
      have hw1 : (w i:ℝ) ≤ (c:ℝ)-1 := by exact_mod_cast (hw i).2
      constructor <;> linarith
    refine ⟨sum_nonneg (fun i _ => mul_nonneg (hpt i).1 (hd i).1),?_⟩
    have h := sum_le_sum (s := (univ : Finset I))
      (fun i _ => mul_le_mul (hpt i).2 (hd i).2 (hd i).1 hcn)
    simpa [mul_comm] using h
  obtain ⟨h0,h1⟩ := hs 0 (Or.inl rfl)
  obtain ⟨h2,h3⟩ := hs 1 (Or.inr rfl)
  simp only [sub_zero] at h0 h1
  refine ⟨u,v,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (0:ℝ) ≤ u by linarith)
  · exact_mod_cast (show (0:ℝ) ≤ v by linarith)
  · dsimp [u,v,K,X]; ring
  · dsimp [u,v,K,X]; ring
  all_goals linarith

#print axioms round_two_adjacent
end Response.Zigzag.Restore

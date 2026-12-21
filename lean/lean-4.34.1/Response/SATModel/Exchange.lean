module

public import Response.SATModel.Walk
@[expose] public section

/-!
The clock-summed cost of killing both extensions.

One test can act on the base family, on the left extension, or on the right
extension, but never on two of them. The three histories are not independent.
After summing over the base clock we can replace the two extension histories
by independent lists, each of the full horizon, without a multiplicative loss.
-/

noncomputable section
namespace Response.SATModel.Walk
open Finset
open scoped BigOperators

variable {A I : Type} [Fintype I] [Nonempty I]

def Separated (X Y Z : I → Set A) : Prop :=
  ∀ i, (Y i = Set.univ ∧ Z i = Set.univ) ∨
    (X i = Set.univ ∧ Z i = Set.univ) ∨ (X i = Set.univ ∧ Y i = Set.univ)

variable (X Y Z : I → Set A) (f : Set A → ℝ)

def joint : ℕ → Set A → Set A → Set A → ℝ
  | 0, U, V, W => f U * dead (U ∩ V) * dead (U ∩ W)
  | n+1, U, V, W => 𝔼 i, joint n (U ∩ X i) (V ∩ Y i) (W ∩ Z i)

def price (r : ℕ) (U V W : Set A) : ℝ :=
  f U * run Y r dead (U ∩ V) * run Z r dead (U ∩ W)

def bill (r k : ℕ) (U V W : Set A) : ℝ :=
  run X k (fun S => price Y Z f r S V W) U

omit [Nonempty I] in
theorem joint_formula (m : ℕ) (U V W : Set A) :
    joint X Y Z f m U V W = 𝔼 F : Fin m → I,
      f (surviving U X F) *
        dead (surviving U X F ∩ surviving V Y F) *
        dead (surviving U X F ∩ surviving W Z F) := by
  induction m generalizing U V W with
  | zero =>
    have h (F : Fin 0 → I) (S : Set A) (T : I → Set A) : surviving S T F = S := by
      ext; simp [surviving]
    simp only [joint,h,Fintype.expect_const]
  | succ m ih => simp only [joint,expect_cons,surviving_cons,ih]

theorem price_mono (hf : 0 ≤ f) (U V W : Set A) : Monotone (fun r => price Y Z f r U V W) := by
  apply monotone_nat_of_le_succ
  intro r
  unfold price
  exact mul_le_mul (mul_le_mul_of_nonneg_left (dead_step Y r _) (hf U)) (dead_step Z r _)
    (run_unit _ _ dead_mem _).1 (mul_nonneg (hf U) (run_unit _ _ dead_mem _).1)

theorem price_step (hf : 0 ≤ f) (r : ℕ) (U V W : Set A) :
    (𝔼 i, price Y Z f r U (V ∩ Y i) W) +
      (𝔼 i, price Y Z f r U V (W ∩ Z i)) - (price Y Z f r U V W + price Y Z f r U V W)
      ≤ price Y Z f (r+1) U V W - price Y Z f r U V W := by
  have h := mul_nonneg (hf U)
    (mul_nonneg (sub_nonneg.mpr (dead_step Y r (U ∩ V)))
      (sub_nonneg.mpr (dead_step Z r (U ∩ W))))
  simp only [price, ← Set.inter_assoc, ← expect_mul, ← mul_expect]
  simp only [run] at h ⊢
  linarith only [h]

theorem bill_step (hs : Separated X Y Z) (hf : 0 ≤ f) (r k : ℕ) (U V W : Set A) :
    (𝔼 i, bill X Y Z f r k (U ∩ X i) (V ∩ Y i) (W ∩ Z i)) ≤
      bill X Y Z f r (k+1) U V W + (bill X Y Z f (r+1) k U V W - bill X Y Z f r k U V W) := by
  let B := bill X Y Z f r k
  have split (i : I) :
      B (U ∩ X i) (V ∩ Y i) (W ∩ Z i) =
      B (U ∩ X i) V W +
      (B U (V ∩ Y i) W + B U V (W ∩ Z i) - (B U V W + B U V W)) := by
    rcases hs i with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩ <;> simp only [h,h',Set.inter_univ] <;> ring
  change (𝔼 i, B (U ∩ X i) (V ∩ Y i) (W ∩ Z i)) ≤ _
  simp only [split, expect_add_distrib, expect_sub_distrib, Fintype.expect_const]
  refine add_le_add le_rfl ?_
  unfold B bill
  simp only [← run_expect, ← run_add, ← run_sub]
  exact run_mono X _ fun S _ => price_step Y Z f hf r S V W

theorem clock_exchange (hs : Separated X Y Z) (hf : 0 ≤ f) (m : ℕ) (U V W : Set A) :
    ∑ k ∈ range (m+1), joint X Y Z f k U V W ≤
      ∑ k ∈ range (m+1), bill X Y Z f m k U V W := by
  induction m generalizing U V W with
  | zero => simp only [Nat.zero_add,sum_range_one]; exact le_rfl
  | succ m ih =>
    let a := fun k => bill X Y Z f m k U V W
    let b := fun k => bill X Y Z f (m+1) k U V W
    have h0 : joint X Y Z f 0 U V W ≤ a 0 := price_mono Y Z f hf U V W (Nat.zero_le m)
    have ht : a (m+1) ≤ b (m+1) :=
      run_mono X _ fun S _ => price_mono Y Z f hf S V W (Nat.le_succ m)
    calc
      _ = (𝔼 i, ∑ k ∈ range (m+1), joint X Y Z f k (U ∩ X i) (V ∩ Y i) (W ∩ Z i)) +
          joint X Y Z f 0 U V W := by
            rw [sum_range_succ',expect_sum_comm]
            rfl
      _ ≤ (𝔼 i, ∑ k ∈ range (m+1), bill X Y Z f m k (U ∩ X i) (V ∩ Y i) (W ∩ Z i)) +
          a 0 := add_le_add (expect_le_expect fun _ _ => ih _ _ _) h0
      _ ≤ (∑ k ∈ range (m+1), (a (k+1) + (b k - a k))) + a 0 := by
            rw [expect_sum_comm]
            exact add_le_add_left (sum_le_sum fun k _ => bill_step X Y Z f hs hf m k U V W) _
      _ ≤ ∑ k ∈ range (m+1+1), b k := by
            rw [sum_add_distrib,sum_sub_distrib,sum_range_succ b (m+1)]
            linarith only [ht, (sum_range_succ' a (m+1)).symm.trans (sum_range_succ a (m+1))]

end Response.SATModel.Walk

#print axioms Response.SATModel.Walk.clock_exchange

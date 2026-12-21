module

public import SATDotNorthMinusPack
public import SATDotRayPrior
@[expose] public section

/-! The only true-prior numbers here are the rayUpper values already
used to prove the 2496-coordinate channel enclosure. -/
namespace Response.SATSign.Middle.NorthFinite.Arms
set_option exponentiation.threshold 1024
set_option maxRecDepth 12000
open Finset Minus

def intSum (a b : ℕ) (f : ℕ → ℕ) := ((List.range' a (b-a)).map f).sum

lemma intSum_eq {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) :
    intSum a b f = ∑ s ∈ Ico a b, f s := by
  rw [intSum,← List.sum_toFinset f List.nodup_range',List.toFinset_range'_1,
    Nat.add_sub_of_le hab]

lemma intSum_cast {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℕ) :
    (intSum a b f : ℝ) = ∑ s ∈ Ico a b, (f s:ℝ) := by
  rw [intSum_eq hab,Nat.cast_sum]

def high (z k : ℕ) := read z k + 3844*(1+k)
def delta (z k : ℕ) := high z k - read z (k+1)
def shortRaw (z : ℕ) := intSum 98 400 (fun s =>
  intSum 0 26 (fun t => delta z (s+t)^2)) + 26*delta z 400*high z 400
def costS (z : ℕ) := 1681*shortRaw z / (950*R)+1

noncomputable section
variable {z : ℕ}

def Valid (a : ℕ) := ∀ {k : ℕ}, k ≤ 426 →
  (read a k:ℝ) ≤ V k * R ∧ V k * R ≤ (read a k:ℝ) + 3844*(1 + (k:ℝ))
theorem valid_packed : Valid (packed 426 seed) := fun {_} hk => Arms.bound hk

lemma lower (hz : Valid z) {k : ℕ} (hk : k ≤ 426) :
    (read z k:ℝ) ≤ V k * R := (hz hk).1

lemma upper (hz : Valid z) {k : ℕ} (hk : k ≤ 426) :
    V k * R ≤ (high z k:ℝ) := by
  rw [high]
  push_cast
  exact (hz hk).2

lemma gap_le (hz : Valid z) {k : ℕ} (hk : k < 426) :
    gap V k * R ≤ (delta z k:ℝ) := by
  have h := sub_le_sub (upper hz hk.le) (lower hz hk)
  rw [← sub_mul] at h
  have hs : (read z (k+1):ℝ) ≤ (high z k:ℝ) :=
    sub_nonneg.mp ((mul_nonneg (show 0 ≤ V k - V (k+1) from
      sub_nonneg.mpr (by
        unfold V
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (v_mem i).1 (v_mem i).2.le (Nat.le_succ k)) (w_nonneg i)))
        (Nat.cast_nonneg _)).trans h)
  rw [delta,Nat.cast_sub (by exact_mod_cast hs)]
  exact h

lemma upperNat (x : ℕ) {d : ℕ} (hd : 0 < d) :
    (x:ℝ)/d ≤ ((x/d+1:ℕ):ℝ) := by
  simpa only [Nat.cast_add,Nat.cast_one] using (div_nat x hd).2

lemma shortRaw_le (hv : Decreasing V) (hz : Valid z) :
    ((∑ s ∈ Ico 98 400, ∑ t ∈ range 26, gap V (s+t)^2) +
      26 * gap V 400 * V 400) * (R:ℝ)^2 ≤ shortRaw z := by
  unfold shortRaw
  rw [add_mul,Nat.cast_add,intSum_cast (by decide : 98 ≤ 400),sum_mul]
  apply add_le_add
  · apply sum_le_sum
    intro s hs
    have hs' := (mem_Ico.mp hs).2
    rw [intSum_cast (by decide : 0 ≤ 26),sum_mul,range_eq_Ico]
    apply sum_le_sum
    intro t ht
    have ht' := (mem_Ico.mp ht).2
    rw [Nat.cast_pow,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (hv.gap_nn _) (Nat.cast_nonneg _))
      (gap_le hz (by omega)) 2
  · push_cast
    rw [show 26 * gap V 400 * V 400 * (R:ℝ)^2 =
      26 * (gap V 400*R) * (V 400*R) by ring]
    apply mul_le_mul _ (upper hz (by decide)) (mul_nonneg (hv.nn _) (by positivity)) (by positivity)
    exact mul_le_mul_of_nonneg_left (gap_le hz (by decide)) (by norm_num)

lemma shortPrice_le (hv : Decreasing V) (hz : Valid z) :
    shortPrice V * R ≤ costS z := by
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr (by decide)
  refine le_trans ?_ (upperNat (1681*shortRaw z) (by decide : 0 < 950*R))
  push_cast
  apply (le_div_iff₀ (by positivity)).mpr
  unfold shortPrice
  linarith only [shortRaw_le hv hz]

end
end Response.SATSign.Middle.NorthFinite.Arms

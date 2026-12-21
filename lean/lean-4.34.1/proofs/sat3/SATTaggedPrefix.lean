module

public import SATTaggedBudget
public import SATTaggedIncome
@[expose] public section

/-! Signed pricing of decreasing moment sequences. A suffix only has
to expose its largest nonnegative prefix sum; no individual clipping
of a negative row is allowed in the middle of a ceilingSum. -/
namespace Response.SATSign.Tagged.Packing
open Response.SAT Finset
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior

def ceilingSum (c : ℕ → ℤ) : ℕ → ℕ → ℤ
  | _, 0 => 0
  | k, n+1 => max 0 (c k + ceilingSum c (k+1) n)

theorem prefix_ge (c : ℕ → ℤ) (k n : ℕ) : 0 ≤ ceilingSum c k n := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [ceilingSum];exact le_max_left _ _

theorem prefix_le (c : ℕ → ℤ) (k n : ℕ) (q : ℕ → ℝ)
    (hq : Antitone q) (hn : ∀ i, 0 ≤ q i) :
    ∑ i ∈ range n, (c (k+i):ℝ) * q (k+i) ≤ (ceilingSum c k n:ℝ) * q k := by
  induction n generalizing k with
  | zero => simp [ceilingSum]
  | succ n ih =>
    rw [sum_range_succ',add_comm,add_zero]
    have h₁ := ih (k+1)
    have h₂ := mul_le_mul_of_nonneg_left (hq (Nat.le_succ k))
      (show (0:ℝ) ≤ ↑(ceilingSum c (k+1) n) by exact_mod_cast prefix_ge c (k+1) n)
    rw [show (fun i => (c (k+(i+1)):ℝ) * q (k+(i+1))) = (fun i => (c (k+1+i):ℝ)*q (k+1+i)) by
      funext i;rw [show k+(i+1)=k+1+i by omega]]
    refine le_trans (add_le_add (le_refl _) (h₁.trans h₂)) ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hn k)
    rw [ceilingSum,← Int.cast_add]
    exact Int.cast_le.mpr (le_max_right _ _)

theorem prefix_mono (c : ℕ → ℤ) (k n : ℕ) (q : ℕ → ℝ)
    (hq : Antitone q) (hn : ∀ i, 0 ≤ q i) {x : ℝ} (hx : q k ≤ x) :
    ∑ i ∈ range n, (c (k+i):ℝ) * q (k+i) ≤ (ceilingSum c k n:ℝ) * x :=
  (prefix_le c k n q hq hn).trans
    (mul_le_mul_of_nonneg_left hx (by exact_mod_cast prefix_ge c k n))

noncomputable def R (Γ : ChannelLaw) (i : ℕ) := r Γ (i+1)
noncomputable def B (Γ : ChannelLaw) (i : ℕ) := taggedAmount rate Γ (i+1)
noncomputable def D (Γ : ChannelLaw) (i : ℕ) := highBlueR rate Γ (i+1) 2

theorem Banti (Γ : ChannelLaw) : Antitone (B Γ) := by
  intro i j h
  unfold B taggedAmount
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
    (blue_anti Γ (Nat.add_le_add_right h 1) le_rfl) (by positivity)

theorem Bpos (Γ : ChannelLaw) (i : ℕ) : 0 ≤ B Γ i := by
  unfold B taggedAmount
  exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (highBlueR_nonneg rate_pos.le Γ _ _)

theorem Ranti (Γ : ChannelLaw) : Antitone (R Γ) :=
  fun _ _ h => blue_anti Γ (Nat.add_le_add_right h 1) le_rfl

theorem Danti (Γ : ChannelLaw) : Antitone (D Γ) :=
  fun _ _ h => blue_anti Γ (Nat.add_le_add_right h 1) le_rfl

theorem Bprice {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hm : 0.393 ≤ mixed Γ 2 0) (c : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range n, (c i:ℝ) * B Γ i ≤ (ceilingSum c 0 n:ℝ) * 0.012 := by
  simpa only [zero_add] using prefix_mono c 0 n (B Γ) (Banti Γ) (Bpos Γ)
    (amount_le hc hm (by decide : 0 < 1))

theorem Dprice {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hm : 0.393 ≤ mixed Γ 2 0) (c : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range n, (c i:ℝ) * D Γ i ≤ (ceilingSum c 0 n:ℝ) * 0.056 := by
  simpa only [zero_add] using prefix_mono c 0 n (D Γ) (Danti Γ)
    (fun _ => highBlueR_nonneg rate_pos.le Γ _ _) (price₂ hc hm)

#print axioms Bprice
#print axioms Dprice
end Response.SATSign.Tagged.Packing
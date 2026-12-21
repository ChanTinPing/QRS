module

public import ERBandPins
@[expose] public section

/-! The terminal transcript cost fits the early-size allowance with
pin depths ranging up to the square root of the host size. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

def depths (i : ℕ) := ⌊(host i:ℝ)^(1/2:ℝ)⌋₊

theorem depth_bounds (l i : ℕ) : 0 < depths i ∧ depths i ≤ earlyPairs l i := by
  have one : 1 ≤ (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  exact ⟨Nat.floor_pos.mpr (one_le_rpow one (by norm_num)),
    Nat.floor_mono (rpow_le_rpow_of_exponent_le one (by norm_num : (1/2:ℝ) ≤ 19/20))⟩

private theorem price_log (x y : ℕ) (hy : 2*y ≤ 2*x+1) (t : ℕ) :
    log ((((2*x*y*2)^t+1:ℕ):ℝ)) ≤ 1 + t*(2*log (2*(x:ℝ)+1)) := by
  have bound : 2*x*y*2 ≤ (2*x+1)^2 := by
    nlinarith only [Nat.mul_le_mul_left (2*x) hy]
  have hi : (2*x*y*2)^t+1 ≤ 2*((2*x+1)^2)^t :=
    (Nat.add_le_add (Nat.pow_le_pow_left bound t) (show 1 ≤ ((2*x+1)^2)^t by exact Nat.one_le_iff_ne_zero.mpr (by positivity))).trans_eq
      (two_mul _).symm
  have lt := log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr hi)
  push_cast at lt
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at lt
  push_cast at lt
  push_cast
  linarith only [lt,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

variable {d : ℝ} (hd : 0 < d)
include hd in
theorem terminal_cost (A : Type) [Fintype A] (l : ℕ) :
    ∀ᶠ i in atTop, ∀ t ∈ range (depths i),
      log (Fintype.card (Message l A (N d l i) t):ℝ) ≤ endPrice d l i (earlyPairs l i) := by
  filter_upwards [(count_top hd l).eventually (eventually_ge_atTop (Fintype.card A))] with i large
  intro t ht
  have cm : Fintype.card A ≤ M d l i := large.trans (Nat.le_mul_of_pos_right _ (B_pos l))
  have card : Fintype.card (Message l A (N d l i) t) =
      (2*M d l i*Fintype.card A*2)^t+1 := by
    simp [Message,Window.Transcript,Slots,M,mul_comm]
  rw [card]
  refine (price_log _ _ (by omega) t).trans ?_
  have h : (t:ℝ) < earlyPairs l i := by
    exact_mod_cast (mem_range.mp ht).trans_le (depth_bounds l i).2
  have p := log_nonneg (show 1 ≤ 2*(M d l i:ℝ)+1 by simp)
  have a : 1 ≤ (B l:ℝ) := by exact_mod_cast B_pos l
  unfold endPrice
  nlinarith [Nat.cast_nonneg (α:=ℝ) t]

#print axioms terminal_cost
end Response.ERLower.Macro

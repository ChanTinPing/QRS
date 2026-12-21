module

public import ERGraphCode
public import ERBandDepth
@[expose] public section

/-! A polynomial count of the actual bit positions, uniform in the
row and in the transcript depth. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} (hd : 0 < d)

theorem speed_le (i : ℕ) : speed i ≤ (host i:ℝ) := by
  have one : 1 ≤ (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  simpa only [speed,Real.rpow_one] using
    rpow_le_rpow_of_exponent_le one (show (1/4:ℝ) ≤ 1 by norm_num)

theorem depth_le (i : ℕ) : depths i ≤ host i := by
  have one : 1 ≤ (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  have he := rpow_le_rpow_of_exponent_le one (show (1/2:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at he
  exact Nat.floor_le_of_le he

include hd in
theorem digit_bound (l : ℕ) (A : Type) [Fintype A] :
    ∀ᶠ i in atTop, ∀ n t : ℕ, n ≤ N d l i → t < depths i →
      (Fintype.card (Digits l A n t):ℝ) ≤ 10*(host i:ℝ)^4 := by
  filter_upwards [host_top.eventually (eventually_ge_atTop d),
    host_top.eventually (eventually_ge_atTop (l+1:ℝ)),
    host_top.eventually (eventually_ge_atTop (Fintype.card A:ℝ))] with i big high ha
  intro n t hn ht
  let x := (host i:ℝ)
  have one : 1 ≤ x := by unfold x; exact_mod_cast NeZero.pos (host i)
  have pos : 0 < x := by linarith
  have sm := (div_le_iff₀ pos).mp (sub_nonneg.mp (size_bounds hd l i).1)
  have lim : (n:ℝ)*B l ≤ x^2 := by
    have le : n*B l ≤ M d l i := Nat.mul_le_mul_right _ hn
    have hl := Nat.cast_le (α:=ℝ) |>.mpr le
    rw [Nat.cast_mul] at hl
    change d ≤ x at big
    nlinarith only [hl,sm,mul_le_mul_of_nonneg_right big pos.le,Nat.cast_nonneg (α:=ℝ) (M d l i)]
  have ln : (n:ℝ) ≤ x^2 := by
    have b : 1 ≤ (B l:ℝ) := by exact_mod_cast B_pos l
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) b).trans lim
  have lt : (t:ℝ) ≤ x := by unfold x; exact_mod_cast ht.le.trans (depth_le i)
  rw [digits_count]
  push_cast
  refine le_trans (b:=x^2*x+((2*x^2)^2+(x*(2*x^2*x*2)+1))) ?_ ?_
  · gcongr
  change _ ≤ 10*x^4
  have x₃ : x^3 ≤ x^4 := pow_le_pow_right₀ one (by decide)
  nlinarith only [x₃,one_le_pow₀ (n:=4) one]

end Response.ERLower.Macro

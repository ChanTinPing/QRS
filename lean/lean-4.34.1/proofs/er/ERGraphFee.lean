module

public import ERGraphSize
@[expose] public section

/-! The guard cost tends to zero per row and per pin depth. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

def guardFee (A : Type) [Fintype A] (l n h t : ℕ) (r c : ℝ) :=
  exposure A l n (n*B l-h) r * (Fintype.card (Digits l A n t)*c) +
    Fintype.card (Digits l A n t) * Real.exp (-c)

def guardAllowance (A : Type) [Fintype A] (i : ℕ) :=
  (40*(Fintype.card A:ℝ)+10) * ((host i:ℝ)^5 * exp (-speed i))

theorem guardAllowance_zero (A : Type) [Fintype A] : Tendsto (guardAllowance A) atTop (𝓝 0) := by
  unfold guardAllowance
  simpa only [mul_zero] using (rapid 5).const_mul (40*(Fintype.card A:ℝ)+10)

variable {d : ℝ} (hd : 0 < d)
include hd in
theorem fee_small (l : ℕ) (A : Type) [Fintype A] :
    ∀ᶠ i in atTop, ∀ n t : ℕ, n ≤ N d l i → t < depths i →
      hiddenPairs l i < n*B l →
      guardFee A l n (hiddenPairs l i) t (radius i) (speed i) ≤ guardAllowance A i := by
  filter_upwards [digit_bound hd l A,exposure_uniform hd A l] with i count est
  intro n t top ht size
  have hn : 0 < n := Nat.pos_of_ne_zero fun eq => by simp [eq] at size
  have h := est n _ top (Nat.sub_le _ _) hn (Nat.sub_pos_of_lt size)
  have hc := count n t top ht
  have sp := speed_pos i
  have pos : 1 ≤ (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  have lo : 0 ≤ lossTail A i := by unfold lossTail; positivity
  unfold guardFee
  refine le_trans (b:=lossTail A i * (10*(host i:ℝ)^4*host i) +
    10*(host i:ℝ)^4 * exp (-speed i)) ?_ ?_
  · have := speed_le i
    gcongr
  unfold lossTail guardAllowance
  have up : (host i:ℝ)^4 ≤ (host i:ℝ)^5 := pow_le_pow_right₀ pos (by decide)
  linarith only [mul_le_mul_of_nonneg_right up (exp_pos (-speed i)).le]

end Response.ERLower.Macro

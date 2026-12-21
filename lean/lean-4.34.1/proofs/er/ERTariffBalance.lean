module

public import ERTariffScale
@[expose] public section

/-! The depth covers the ratio of old coordinates to open sockets
with four powers of the clipping scale to spare. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

private theorem clip_arithmetic {x H D T c : ℝ} (one : 1 ≤ x) (ct : 2*c ≤ x^4)
    (ht : x^10 ≤ 2*T) (reserve : x^18 ≤ H) (size : D ≤ c*x^20) :
    D/H ≤ T*(x⁻¹)^4 := by
  have pos : 0 < x := by linarith
  have posT : 0 < T := by linarith [show 0 < x^10 by positivity]
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) reserve)]
  refine size.trans (le_trans ?_ (mul_le_mul_of_nonneg_left reserve (by positivity)))
  rw [inv_pow]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right ct (pow_nonneg pos.le 6),ht]

theorem clip_balance {d : ℝ} (hd : 0 < d) (A : Type) [Fintype A] (l : ℕ) :
    ∀ᶠ i in atTop, ∀ n : ℕ, n ≤ N d l i →
      (Fintype.card (Slots (n*B l) × A):ℝ) / reserveSlots l i ≤
        (depths i:ℝ)*(clipScale i)⁻¹^4 := by
  filter_upwards [clip_top.eventually (eventually_ge_atTop (1:ℝ)),
    ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp clip_top).eventually
      (eventually_ge_atTop (2*(d*Fintype.card A)))] with i hi large
  intro n hn
  refine clip_arithmetic (c:=d*Fintype.card A) hi large (clip_depth l i)
    (clip_reserve l i) ?_
  have pos : 0 < (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  have size := (div_le_iff₀ pos).mp (sub_nonneg.mp (size_bounds hd l i).1)
  have top : ((n*B l:ℕ):ℝ) ≤ (M d l i:ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul_right _ hn)
  rw [clip_pow]
  simp only [Slots,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  rw [Nat.cast_mul] at top
  linarith only [mul_le_mul_of_nonneg_right size (Nat.cast_nonneg (α:=ℝ) (Fintype.card A)),
    mul_le_mul_of_nonneg_right top (Nat.cast_nonneg (α:=ℝ) (Fintype.card A))]

end Response.ERLower.Macro

module

public import ERBandScale
@[expose] public section

/-! The failure bound is uniform over the late window, even after
multiplication by a fixed power of the terminal size. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

def lossTail (A : Type) [Fintype A] (i : ℕ) :=
  4*(Fintype.card A:ℝ)*exp (-speed i)

theorem loss_rapid (A : Type) [Fintype A] (j : ℕ) :
    Tendsto (fun i => (host i:ℝ)^j * lossTail A i) atTop (𝓝 0) := by
  simpa only [lossTail,mul_zero,mul_left_comm] using
    (rapid j).const_mul (4*(Fintype.card A:ℝ))

theorem loss_small (A : Type) [Fintype A] : ∀ᶠ i in atTop, lossTail A i < 1 := by
  simpa only [pow_zero,one_mul] using (loss_rapid A 0).eventually (gt_mem_nhds zero_lt_one)

variable {d : ℝ} (hd : 0 < d)
include hd in
theorem exposure_uniform (A : Type) [Fintype A] (l : ℕ) :
    ∀ᶠ i in atTop, ∀ n m : ℕ, n ≤ N d l i → m ≤ n*B l → 0 < n → 0 < m →
      exposure A l n m (radius i) ≤ lossTail A i := by
  filter_upwards [speed_top.eventually (eventually_ge_atTop (d*(2*(B l:ℝ))^2)),
    speed_top.eventually (eventually_ge_atTop (d*2^2))] with i large risk₂
  intro n m top sub hn hm
  have pos : 0 < (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  have size := (div_le_iff₀ pos).mp (sub_nonneg.mp (size_bounds hd l i).1)
  have max : ((n*B l:ℕ):ℝ) ≤ d * host i := by
    have le : n*B l ≤ M d l i := Nat.mul_le_mul_right _ top
    exact (Nat.cast_le.mpr le).trans (by linarith [Nat.cast_nonneg (α:=ℝ) (M d l i)])
  have lo : n ≤ n*B l := Nat.le_mul_of_pos_right _ (B_pos l)
  have hb : 0 < (B l:ℝ) := by exact_mod_cast B_pos l
  have a := bounded_risk hn (by positivity) ((Nat.cast_le.mpr lo).trans max) large
  have b := bounded_risk hm (by norm_num) ((Nat.cast_le.mpr sub).trans max) risk₂
  unfold exposure lossTail
  nlinarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (Fintype.card A)),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) (Fintype.card A))]

end Response.ERLower.Macro

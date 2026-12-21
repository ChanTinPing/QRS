module

public import ERBandStage
@[expose] public section

/-! A common polynomial window fits every late stage. Its exception
probability decays faster than any reciprocal power of the host size. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

def radius (i : ℕ) := (host i:ℝ)^(3/4:ℝ)
def speed (i : ℕ) := (host i:ℝ)^(1/4:ℝ)

theorem host_top : Tendsto (fun i => (host i:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (show Tendsto host atTop atTop from
    tendsto_atTop.2 fun j => (eventually_ge_atTop j).mono (fun i h => by unfold host; omega))

theorem speed_top : Tendsto speed atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp host_top

theorem speed_pos (i : ℕ) : 0 < speed i := by
  have pos : 0 < (host i:ℝ) := by exact_mod_cast NeZero.pos (host i)
  unfold speed
  positivity

theorem speed_pow (i : ℕ) : speed i ^ 4 = (host i:ℝ) := by
  rw [speed,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem radius_sq (i : ℕ) : radius i ^ 2 = (host i:ℝ) * speed i ^ 2 := by
  rw [radius,speed,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  conv_rhs => lhs; rw [← Real.rpow_one (host i:ℝ)]
  rw [← Real.rpow_add (by exact_mod_cast NeZero.pos (host i) : 0 < (host i:ℝ))]
  norm_num

theorem rapid (j : ℕ) :
    Tendsto (fun i => (host i:ℝ)^j * exp (-speed i)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,pow_mul,speed_pow] using
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4*j)).comp speed_top

theorem bounded_risk {x d : ℝ} {n i : ℕ} (hn : 0 < n) (hx : 0 < x)
    (bound : (n:ℝ) ≤ d * host i) (large : d*x^2 ≤ speed i) :
    SATGraph.risk n x (radius i) ≤ exp (-speed i) := by
  rw [SATGraph.risk,exp_le_exp,neg_div,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  have he : (n:ℝ)*x^2 ≤ host i * speed i := by
    refine (mul_le_mul_of_nonneg_right bound (sq_nonneg x)).trans ?_
    rw [mul_comm d,mul_assoc]
    exact mul_le_mul_of_nonneg_left large (Nat.cast_nonneg _)
  rw [radius_sq]
  have sp := speed_pos i
  nlinarith only [mul_le_mul_of_nonneg_left he sp.le,
    (show 0 ≤ (host i:ℝ)*speed i^2 by positivity)]

end Response.ERLower.Macro

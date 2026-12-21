module

public import SATReversePoissonTrialPrice
public import Mathlib.Analysis.Normed.Group.Tannery
@[expose] public section

/-! XXVI (8): the compatible star experiments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}

open WindowTrace.FixedBank.Palm
variable {m n : ℕ}

namespace Budget
open Real
abbrev tau₀ : ℝ := max Boundary.rate 0
abbrev w (n : ℕ) := (armCost n).toReal
def err (ε : ℝ) (M N : ℕ) := if N ≤ M then ε else (N:ℝ)*log 2

theorem mass : HasSum w 1 := by
  exact (mass_total (d:=tau₀) (le_max_right _ _)).congr_fun (fun i=>armCost_real i)

theorem affine_mass (a : ℝ) : HasSum (fun n=>w n * (a + (n:ℝ))) (a + tau₀) := by
  have h : HasSum (fun n=>w n * (n:ℝ)) tau₀ := by
    simpa only [w,armCost_real,tau₀] using (mass_mean (d:=tau₀) (le_max_right _ _))
  simpa only [one_mul,mul_add] using (mass.mul_right a).add h

theorem weight_bound {ε : ℝ} (he : 0 < ε) (M m n : ℕ) :
    ‖w n * err ε M (n+m)‖ ≤ w n * ((ε + (m:ℝ)) + (n:ℝ)) := by
  rw [norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  unfold err
  split
  · rw [Real.norm_of_nonneg he.le]
    linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) n]
  · have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    have hn : 0 ≤ log 2 := log_nonneg (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hn)]
    refine (mul_le_of_le_one_right (Nat.cast_nonneg _) hl).trans ?_
    rw [Nat.cast_add]
    linarith

theorem inside {ε : ℝ} (he : 0 < ε) (M m : ℕ) :
    Summable (fun n=>w n * err ε M (n+m)) :=
  Summable.of_norm_bounded (affine_mass (ε + (m:ℝ))).summable (weight_bound he M m)

theorem inner_limit {ε : ℝ} (he : 0 < ε) (m : ℕ) :
    Tendsto (fun M=>∑' n,w n * err ε M (n+m)) atTop (𝓝 ε) := by
  have hs := (mass.mul_right ε).tsum_eq
  rw [one_mul] at hs
  have hd := tendsto_tsum_of_dominated_convergence
    (f:=fun M n=>w n * err ε M (n+m)) (g:=fun n=>w n * ε)
    (𝓕:=atTop) (affine_mass (ε + (m:ℝ))).summable (fun n=>?_ )
    (.of_forall fun M=>weight_bound he M m)
  · rw [hs] at hd
    exact hd
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (n+m)] with M h
    simp [err,h]

theorem outer_bound {ε : ℝ} (he : 0 < ε) (M m : ℕ) :
    ‖w m * ∑' n,w n * err ε M (n+m)‖ ≤ w m * ((ε + tau₀) + (m:ℝ)) := by
  rw [norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [add_right_comm ε tau₀,←(affine_mass (ε + (m:ℝ))).tsum_eq]
  exact (norm_tsum_le_tsum_norm (inside he M m).norm).trans
    ((inside he M m).norm.tsum_le_tsum (weight_bound he M m) (affine_mass _).summable)

theorem outside {ε : ℝ} (he : 0 < ε) (M : ℕ) :
    Summable (fun m=>w m * ∑' n,w n * err ε M (n+m)) :=
  Summable.of_norm_bounded (affine_mass (ε + tau₀)).summable (outer_bound he M)

theorem cutoff {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, 3 ≤ M ∧ (∑' m,w m * ∑' n,w n * err ε M (n+m)) ≤ 2*ε := by
  have hd := tendsto_tsum_of_dominated_convergence
    (f:=fun M m=>w m * ∑' n,w n * err ε M (n+m)) (g:=fun m=>w m * ε)
    (𝓕:=atTop) (affine_mass (ε + tau₀)).summable (fun m=>(inner_limit he m).const_mul (w m))
    (.of_forall fun M=>outer_bound he M)
  rw [(mass.mul_right ε).tsum_eq,one_mul] at hd
  exact ((eventually_ge_atTop 3).and (hd.eventually (ge_mem_nhds (by linarith : ε < 2*ε)))).exists

#print axioms cutoff
end Budget
end Response.SATModel.ReverseReport.Cavity

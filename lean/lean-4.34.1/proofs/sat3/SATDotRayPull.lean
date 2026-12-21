module

public import SATDotRayReverse
public import SATDotRayPositive
public import SATDotRayBoth
@[expose] public section
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Race
open Response.SAT Response.SAT.Reflection Response.SAT.Reflection.Ray
open Response.SATSign.Schur (binMass binMass_nonneg)
open Response.SATModel.Field.Mesh.Ray (point coin pin pin_eval point_pos coin_nn)
open Response.SATModel.Boundary (prior)
open Response.SATSign.DotMoment
open Markov.Schur (y)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def active (x : Arms.Idx) := (point x.1).val
def fade (x : Arms.Idx) := 1-(point x.2).val
theorem fade_range (x : Arms.Idx) : 0 ≤ fade x ∧ fade x < 1 :=
  ⟨sub_nonneg.mpr (point x.2).property.2,sub_lt_self _ (point_pos _)⟩
theorem act (x : Arms.Idx) (a : ER.UnitInterval) :
    active x * a.val ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (point x.1).property.1 a.property.1,
   (mul_le_of_le_one_left a.property.1 (point x.1).property.2).trans a.property.2⟩

def step (x : Arms.Idx) (o a : ix) (z : Input) := transition (fade x)
  (active x*z.2.val) (active x*z.1.val) o a
def pull (x : Arms.Idx) (a : ix) (z : Input) :=
  innerRead (fade x) (active x*z.2.val) a.1 * value (fade x) (active x*z.1.val) a.2
theorem step_cont (x : Arms.Idx) (o a : ix) : Continuous (step x o a) := by
  unfold step transition binMass
  fun_prop
theorem step_nn (x : Arms.Idx) (o a : ix) (z : Input) : 0 ≤ step x o a z :=
  mul_nonneg (mul_nonneg (by unfold Observation.coeff;positivity) (pow_nonneg (fade_range x).1 _))
    (mul_nonneg (binMass_nonneg (act x z.2).1 (act x z.2).2 _ _)
      (binMass_nonneg (act x z.1).1 (act x z.1).2 _ _))

theorem pull_cont (x : Arms.Idx) (a : ix) : Continuous (pull x a) := by
  have hd (b : ER.UnitInterval) : den (fade x) (active x * b.val) ≠ 0 := by
    unfold den
    exact (show 0 < 1-fade x*(1-active x*b.val) by
      nlinarith only [(fade_range x).2,mul_nonneg (fade_range x).1 (act x b).1]).ne'
  unfold pull innerRead value den
  fun_prop (disch := intro z; exact hd _)

theorem pull_sum (Q0 : ChannelLaw) (x : Arms.Idx) (a : ix) :
    HasSum (fun o => ∫ z, step x o a z ∂Q0.toMeasure)
      (∫ z, pull x a z ∂Q0.toMeasure) := by
  have h (z : Input) : HasSum (fun o => step x o a z) (pull x a z) :=
    full_column (fade_range x) (act x z.2) (act x z.1) a
  refine hasSum_integral_of_dominated_convergence (fun o z => step x o a z)
    (fun o => (step_cont x o a).aestronglyMeasurable)
    (fun o => Eventually.of_forall fun z => (Real.norm_of_nonneg (step_nn x o a z)).le)
    (Eventually.of_forall fun z => (h z).summable) ?_ (Eventually.of_forall h)
  simp_rw [fun z => (h z).tsum_eq]
  exact compact_int (pull_cont x a)

def tray (ν Q0 : ChannelLaw) (o a : ix) :=
  y ν a * ∑ x, Arms.w x * ∫ z, step x o a z ∂Q0.toMeasure
def tally (ν Q0 : ChannelLaw) (a : ix) :=
  y ν a * ∑ x, Arms.w x * ∫ z, pull x a z ∂Q0.toMeasure

theorem tally_sum (ν Q0 : ChannelLaw) (a : ix) :
    HasSum (fun o => tray ν Q0 o a) (tally ν Q0 a) := by
  exact (hasSum_sum (s := univ) (fun x _ => (pull_sum Q0 x a).mul_left (Arms.w x))).mul_left _

theorem tray_nonneg {ν : ChannelLaw} (hv : Calibrated prior ν) (Q0 : ChannelLaw)
    (o a : ix) : 0 ≤ tray ν Q0 o a := by
  apply mul_nonneg (jointDefect_nonneg hv _ _)
  refine sum_nonneg fun x _ => mul_nonneg ?_ (integral_nonneg (step_nn x o a))
  rw [←pair_coin]
  exact mul_nonneg (coin_nn _) (coin_nn _)

#print axioms tally_sum
end Response.SATSign.Middle.NorthFinite.Atom.Race

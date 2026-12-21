module

public import SATTaggedCurve
public import SATTaggedMean
public import Response.SATSign.SchurPrior
public import Response.SATModel.Boundary
@[expose] public section

/-! The expectation of the curvature majorant on the chosen physical
arm, computed through the existing signed Schur moment certificate. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory
open Response.SAT
open Response.SATModel.Boundary (density density_range rate rate_pos in_box)
local notation "actualP" => Response.SATModel.Boundary.prior
open Response.ER (UnitInterval)
open Schur (trueZ trueZ_of_prior armBern_sound bernPolynomial bernPolynomial_eval)

def ordin (i : ℕ) : ℤ :=
  [1051050,-926040,1274740,-851568,395664,-98375,23940,945].getD i 0

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 18000 in
theorem small_bern : (Schur.bern 7 ordin 0).2 ≤ 205800 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem bern_eval (x : ℝ) :
    (bernPolynomial 7 ordin 0).eval x = 1050000*bound x := by
  rw [bernPolynomial_eval]
  norm_num [Finset.sum_range_succ,Nat.choose,ordin,bound,List.getD]
  ring

theorem actual_mean :
    (∫ b, bound b.val ∂(armPrior rate actualP).toMeasure) ≤ 196/1000 := by
  have hl : (alphaNumerators.lo:ℝ)/(alphaScale:ℝ) ≤ density :=
    le_trans (by norm_num [alphaNumerators,alphaScale,Response.SATModel.Field.lower]) density_range.1.le
  have hu : density ≤ (alphaNumerators.hi:ℝ)/(alphaScale:ℝ) :=
    le_trans density_range.2.le (by norm_num [alphaNumerators,alphaScale,Response.SATModel.Field.upper])
  have h := (armBern_sound 7 ordin 0 actualP rate_pos.le (by decide)
    (trueZ_of_prior actualP in_box.1 hl hu)).2
  have hh : ((Schur.bern 7 ordin 0).2:ℝ) ≤ 205800 := by exact_mod_cast small_bern
  simp_rw [bern_eval] at h
  rw [integral_const_mul] at h
  linarith only [h,hh]

theorem actual_second (x y z : UnitInterval) :
    let g := highAverageOpp (armPrior rate actualP)
    g (mult (mult x y) z) - g (mult x y) - (g (mult x z) - g x) ≤
      (196/1000:ℝ)*(1-z.val)*(1-y.val) :=
  avg_second bound_majorant (fun t ht => (bound_pos t ht).le) bound_anti
    (compact_int (by unfold bound; fun_prop)) actual_mean x y z

#print axioms actual_second
end Response.SATSign.Tagged

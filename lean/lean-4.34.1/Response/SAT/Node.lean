module

public import Response.SAT.Gate
public import Response.SAT.Branch
public import Response.SAT.Site
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law UnitInterval)
open Observation

def alive (x y : UnitInterval) : UnitInterval :=
  ⟨W x.val y.val,by
    rw [balance]
    exact add_nonneg x.property.1 (mul_nonneg (sub_nonneg.mpr x.property.2) y.property.1),
    by unfold W; nlinarith [mul_nonneg (sub_nonneg.mpr x.property.2) (sub_nonneg.mpr y.property.2)]⟩

def fires (x y : UnitInterval) : UnitInterval :=
  ⟨force x.val y.val, mul_nonneg (sub_nonneg.mpr x.property.2) y.property.1,
    (mul_le_of_le_one_right (sub_nonneg.mpr x.property.2) y.property.2).trans
      (sub_le_self _ x.property.1)⟩

def report (x y : UnitInterval) : UnitInterval :=
  ⟨update x.val y.val, div_nonneg (fires x y).property.1 (alive x y).property.1, by
    rcases (alive x y).property.1.eq_or_lt with hh|hh
    · change 0 = W x.val y.val at hh
      simp [update,← hh]
    apply (div_le_one hh).mpr
    change force _ _ ≤ W _ _
    rw [balance]
    exact le_add_of_nonneg_left x.property.1⟩

theorem alive_cont : Continuous (Function.uncurry alive) := by
  unfold Function.uncurry alive W
  fun_prop

theorem fires_cont : Continuous (Function.uncurry fires) := by
  unfold Function.uncurry fires force
  fun_prop

theorem alive_affine : AffinePair alive := by
  constructor
  · exact fun y => ⟨y.val,1-y.val,fun x => by simp [alive,W]; ring⟩
  exact fun x => ⟨x.val,1-x.val,fun y => by simp [alive,W]; ring⟩

theorem fires_affine : AffinePair fires := by
  constructor
  · exact fun y => ⟨y.val,-y.val,fun x => by simp [fires,force]; ring⟩
  exact fun x => ⟨0,1-x.val,fun y => by simp [fires,force]⟩

theorem report_meas : Measurable (Function.uncurry report) := by
  unfold Function.uncurry report update force W
  fun_prop

def like (p : Input × Input) := applyVal alive (after p) / applyVal alive (before p)

theorem like_meas : Measurable like := by
  unfold like applyVal alive W before after
  fun_prop

theorem like_nn (p : Input × Input) : 0 ≤ like p :=
  div_nonneg (alive _ _).property.1 (alive _ _).property.1

def stars (d : ℝ) (μ : ChannelLaw) := coupled (armPair d μ) (armPair d μ)
def siteEntropy (d : ℝ) (μ : ChannelLaw) := ∫ p, logCost (like p) ∂stars d μ
def score (d : ℝ) (μ : ChannelLaw) := siteEntropy d μ - (4*d/3) * edge μ μ μ
def scalar (d : ℝ) (ρ : Law) : Law :=
  ⟨(independent (armPrior d ρ) (armPrior d ρ)).map (Function.uncurry report), by
    constructor
    rw [Measure.map_apply report_meas MeasurableSet.univ]
    simp⟩
end Response.SAT

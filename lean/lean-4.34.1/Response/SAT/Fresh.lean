module

public import Response.SAT.Path
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (UnitInterval Law)
open Observation

def gate (r x y : UnitInterval) := avoid (mult r x) y

theorem gate_cont (r : UnitInterval) : Continuous (Function.uncurry (gate r)) := by
  unfold Function.uncurry gate avoid stay mult
  fun_prop

theorem gate_affine (r : UnitInterval) : AffinePair (gate r) := by
  constructor
  · exact fun y => ⟨1,-r.val*y.val,fun x => by simp [gate,avoid,stay,mult]; ring⟩
  exact fun x => ⟨1,-r.val*x.val,fun y => by simp [gate,avoid,stay,mult]; ring⟩

def fresh (r : Input) (q : Arms) :=
  applyVal (gate r.2) (after q) / applyVal (gate r.1) (before q)
def joinArm (p q : Arms) :=
  (p.1, pairWith mult (p.2,pairWith avoid q))

theorem joined (p q : Arms) :
    like (joinArm p q) = like p * fresh (send p) q := by
  have h (a b y z : UnitInterval) :
      W a.val (b.val * (1-y.val*z.val)) =
        W a.val b.val * (1-update a.val b.val*y.val*z.val) :=
    at_port a.property b.property.1 _ _
  rw [like,like,fresh,div_mul_div_comm]
  exact congrArg₂ (· / ·) (h p.1.2 p.2.2 q.1.2 q.2.2) (h p.1.1 p.2.1 q.1.1 q.2.1)

theorem fresh_cont (r : Input) (hr : r.1.val < 1) : Continuous (fresh r) := by
  have hv (u : UnitInterval) : Continuous (applyVal (gate u)) :=
    continuous_subtypeVal.comp (gate_cont u)
  apply ((hv _).comp (show Continuous after by unfold after; fun_prop)).div
    ((hv _).comp (show Continuous before by unfold before; fun_prop))
  intro p
  exact (sub_pos.mpr (((mul_le_of_le_one_right
    (mul_nonneg r.1.property.1 p.1.1.property.1) p.2.1.property.2).trans
    (mul_le_of_le_one_right r.1.property.1 p.1.1.property.2)).trans_lt hr)).ne'

theorem report_lt (p : Arms) (hp : 0 < p.1.1.val) : (send p).1.val < 1 := by
  change force p.1.1.val p.2.1.val / W p.1.1.val p.2.1.val < 1
  rw [div_lt_one (W_pos hp p.2.1.property.1 p.2.1.property.2),balance]
  linarith

variable {ρ : Law} {μ ν : ChannelLaw}

theorem fresh_mean (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (r : Input) :
    (∫ q, fresh r q ∂coupled μ ν) =
      ∫ x, applyVal (gate r.2) x / applyVal (gate r.1) x ∂independent ρ ρ := by
  simp only [fresh,div_eq_mul_inv]
  exact projection hm hn (gate_cont _) (gate_affine _)
    (continuous_subtypeVal.comp (gate_cont _)).measurable.inv

def slot (μ ν : ChannelLaw) (r : Input) :=
  ∫ q, logCost (fresh r q) ∂coupled μ ν
def appendFee (μ ν : ChannelLaw) (p : Arms) :=
  ∫ q, logCost (like (joinArm p q)) ∂coupled μ ν

theorem signed_append (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) (p : Arms)
    (hp : 0 < p.1.1.val) :
    appendFee μ ν p - appendFee μ μ p =
      like p * (slot μ ν (send p) - slot μ μ (send p)) := by
  simp only [appendFee,slot,joined]
  exact insert_diff _ _ _ (fresh_cont _ (report_lt p hp))
    ((fresh_mean hm hn _).trans (fresh_mean hm hm _).symm)
end Response.SAT
#print axioms Response.SAT.signed_append

module

public import SATReverseEdgeTrial
public import SATEnergyWholeFlags
@[expose] public section

/-! XXVI (8): physical socket experiment. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


theorem applied_cost_meas {X U : Type} [MeasurableSpace X] [MeasurableSpace U]
    {p : X → UnitInterval} {R : X → Bool → ProbabilityMeasure U}
    {q : X → U → UnitInterval} (hp : Measurable p) (hr : ReaderMeas R)
    (hq : Measurable (Function.uncurry q)) (b : Bool) :
    Measurable (fun x=>bitCost (p x) (R x) (q x) b) := by
  have hf : Measurable (fun u : X × U => factor (p u.1) (q u.1) b u.2) := by
    have hm : Measurable (fun z : X × U=>wt (p z.1) b) := (wt_meas b).comp (hp.comp measurable_fst)
    exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
      measurable_const (((wt_meas b).comp hq).div hm)
  exact ((hf.mul hf.log).stronglyMeasurable.integral_kernel_prod_right'
    (κ:=mixKernel hp hr)).measurable

theorem flagBit_meas (A : VPost K ν) (B : CPost K κ) (s : Bool) :
    Measurable (flagBit A B s) := by
  cases s
  · have hv : Measurable (fun z : Flag=>(z.2.1.1,z.1)) := by fun_prop
    have h (b : Bool) := (applied_cost_meas Vprior_meas K.v_meas A.measurable b).comp hv
    have hm : Measurable (fun z : Flag=>z.2.2.1) := by fun_prop
    convert (Measurable.ite (measurableSet_eq_fun hm (measurable_const (a:=true))) (h true) (h false)) using 1
    funext z;rcases z with ⟨t,u,b,c⟩; cases b <;> cases c <;> rfl
  · have hc : Measurable (fun z : Flag=>z.2.1.2) := by fun_prop
    have h (b : Bool) := (applied_cost_meas Cprior_meas K.c_meas B.measurable b).comp hc
    have hm : Measurable (fun z : Flag=>z.2.2.2) := by fun_prop
    convert (Measurable.ite (measurableSet_eq_fun hm (measurable_const (a:=true))) (h true) (h false)) using 1
    funext z;rcases z with ⟨t,u,b,c⟩; cases b <;> cases c <;> rfl

#print axioms flagBit_meas
end Response.SATModel.ReverseReport.Cavity

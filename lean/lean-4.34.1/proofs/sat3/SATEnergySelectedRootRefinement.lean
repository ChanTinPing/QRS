module

public import SATEnergyPhysicalHardLaw
public import SATEnergyCompatibleEdge
public import Response.SATGraph.Suffix
@[expose] public section

/-!
# Refining every branch of a finite signed star keeps its old marginal

The same coordinatewise map is used on the raw production product and on
the selected law. The root compatibility predicate depends only on the
old hard-bit reports. Thus adjoining more records below any frontier
whose outgoing bit law is unchanged leaves the earlier selected star law
unchanged exactly.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

theorem avg_prod_listedArm (p : I → Probe.Law X) (f : I → X → ℝ) :
    avg (listedArm p) (fun x => ∏ i,f i (x i)) = ∏ i,avg (p i) (f i) := by
  simp only [listedArm,avg,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem push_listedArm (p : I → Probe.Law X) (g : I → X → Y) :
    push (listedArm p) (fun x i => g i (x i)) = listedArm (fun i => push (p i) (g i)) := by
  apply law_ext
  intro f
  unfold avg
  apply sum_congr rfl
  intro y _
  congr 1
  have he (x : I → X) : (atom (fun i => g i (x i))).w y =
        ∏ i,(atom (g i (x i))).w (y i) := by
    simp [atom,prod_boole,funext_iff]
  change avg (listedArm p) (fun x => (atom (fun i => g i (x i))).w y) = _
  simp_rw [he]
  exact avg_prod_listedArm p (fun i x => (atom (g i x)).w (y i))

variable {J Z W : Type} [Fintype J] [DecidableEq J] [Fintype Z] [Fintype W]

theorem selected_root_refinement
    (p : I → Probe.Law X) (q : J → Probe.Law Z)
    (f : I → X → Y) (g : J → Z → W)
    (safeLeft : (I → Y) → Prop) (safeRight : (J → W) → Prop) :
    push (rootSelected (listedArm p) (listedArm q)
        (fun a => safeLeft (fun i => f i (a i))) (fun b => safeRight (fun j => g j (b j))))
      (Prod.map (fun a i => f i (a i)) (fun b j => g j (b j))) =
      rootSelected (listedArm (fun i => push (p i) (f i))) (listedArm (fun j => push (q j) (g j)))
        safeLeft safeRight := by
  unfold rootSelected
  let u := fun (a : I → X) i => f i (a i)
  let v := fun (a : J → Z) i => g i (a i)
  let K := rootCompatible safeLeft safeRight
  change push (after (joint (listedArm p) (fun _ => listedArm q)) (keep (fun w => K (Prod.map u v w))))
      (Prod.map u v) = _
  rw [select_push,joint_push_two,push_listedArm,push_listedArm]

#print axioms push_listedArm
#print axioms selected_root_refinement
end Response.SATModel.EnergyBridge

module

public import CriticalQueryTrueResidualForestActualRosterERKernel
public import CriticalQueryTrueResidualForestActualRosterAcyclicVeto
public import CriticalQueryActualLateNativeReferenceClosedCore
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample Reference Poissonization
open scoped Classical
noncomputable section
variable {W : Type*} [LinearOrder W] [Fintype W]

local instance (U : Finset W) : DecidableEq ↥U := LinearOrder.toDecidableEq

theorem forest_roster_reference_acyclic_from_closed
    (R D : Finset W) (q : ℝ) (hq : 0<q) (hq1 : q<1)
    (Z : ({e : Finset W // e∉nativeCoreHoleEdges R D}→Bool)→Prop)
    (B : Finset (↥(R\D)×↥(R\D))→Prop)
    (hClosed : ∀ x : Finset W→Bool,Z (fun e=>x e.val)→∀ a∈D,∀ b∈R\D,x {a,b}=false)
    (hHead : ∀ x : Finset W→Bool,Z (fun e=>x e.val)→erTriangleFree (R∩D) x)
    (hZ : 0<eventProb (bitField (E:={e : Finset W // e∉nativeCoreHoleEdges R D}) q hq.le hq1.le) Z) :
    let P := bitField (E:=Finset W) q hq.le hq1.le
    let A := fun y=>(forestRosterBitGraph (R\D) y).IsAcyclic
    eventProb P (fun x=>Z (fun e=>x e.val)∧erTriangleFree R x∧
      A (fun e=>x e.val)∧B (forestRosterDirected (R\D) (fun e=>x e.val))) /
    eventProb P (fun x=>Z (fun e=>x e.val)∧erTriangleFree R x∧A (fun e=>x e.val)) =
    ∑ s : CanonicalForestState ↥(R\D), if B (forestCanonicalDirected s) then
        (edgeProductConditionedLaw (forestGraphicFeasible forestCanonicalLeft forestCanonicalRight)
          (forest_graphic_empty _ _) q hq hq1).mass s else 0 := by
  dsimp only
  let A := fun y=>(forestRosterBitGraph (R\D) y).IsAcyclic
  have hA : (fun y=>erTriangleFree (R\D) (nativeExtendRosterEdgeBits (R\D) y)∧A y)=A := by
    funext y
    exact propext ⟨And.right,fun h=>⟨forest_roster_acyclic_veto _ _ h,h⟩⟩
  have hh := native_reference_closed_component_fiber_kernel R D q hq hq1 Z
    (fun y=>B (forestRosterDirected (R\D) y)) A hClosed hHead hZ
    (forest_roster_reference_acyclic_positive (R\D) q hq hq1)
  dsimp only at hh
  have hAB : (fun y=>(erTriangleFree (R\D) (nativeExtendRosterEdgeBits (R\D) y)∧A y)∧
      B (forestRosterDirected (R\D) y))=(fun y=>A y∧B (forestRosterDirected (R\D) y)) := by
    funext y
    exact congrArg (fun a : Prop=>a∧B (forestRosterDirected (R\D) y)) (congrFun hA y)
  rw [hh,hA,hAB]
  exact forest_roster_reference_acyclic_event _ q hq hq1 B

#print axioms forest_roster_reference_acyclic_from_closed
end
end JSP960.CriticalQuery.Predictable

module

public import ERReportPinLift
@[expose] public section

/-! On a supported fixed physical nominal branch, the complete
observation (old public label, graph, actual target locations, true
old pins) is losslessly encoded by the restored parent visible
label, graph and pinned addresses. No hidden colour is used. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
open Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {S A Y : Type} (R : Finset S) (r : S) (hr : r ∈ R) (T : ℕ)

abbrev OldOfferVisible :=
  Y × (Graph (OldSlots R) × (SiblingSlots R r → OldSlots R)) × ActualPins T (OldSlots R) A

abbrev ParentOfferVisible := Y × Graph S × ActualPins T S A

def encodeParentVisible (o : OldOfferVisible (A:=A) (Y:=Y) R r T) :
    ParentOfferVisible (A:=A) (Y:=Y) (S:=S) T :=
  (o.1,encodedActualGraph R r hr o.2.1,liftedActualPins R T o.2.2)

theorem encode_parent_visible_injective :
    Function.Injective (encodeParentVisible (A:=A) (Y:=Y) R r hr T) := by
  intro x y h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact congrArg (fun v : ParentOfferVisible (A:=A) (Y:=Y) (S:=S) T => v.1) h
  · exact encoded_actual_graph_injective R r hr (congrArg (fun v : ParentOfferVisible (A:=A) (Y:=Y) (S:=S) T => v.2.1) h)
  · exact liftedActualPins_injective R T (congrArg (fun v : ParentOfferVisible (A:=A) (Y:=Y) (S:=S) T => v.2.2) h)

variable {W : Type} [Fintype W] [Fintype S] [Fintype A] [Fintype Y]
  (p : Probe.Law W) (K : W → Probe.Law (OldOfferVisible (A:=A) (Y:=Y) R r T))

theorem posterior_on_restored_parent_visible
    (v : OldOfferVisible (A:=A) (Y:=Y) R r T) :
    SATGraph.posterior p (fun w => push (K w) (encodeParentVisible R r hr T))
       (encodeParentVisible R r hr T v) = SATGraph.posterior p K v :=
  posterior_injective_recode p K _ (encode_parent_visible_injective R r hr T) v

end Response.ERLower.ReportFixed
#print axioms Response.ERLower.ReportFixed.posterior_on_restored_parent_visible

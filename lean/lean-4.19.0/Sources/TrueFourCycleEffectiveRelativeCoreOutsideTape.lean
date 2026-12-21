module

public import TrueFourCycleNativeCoreResourceLifetime
public import BookPrivateCavityEager
public import BookPrivateCavityTape
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.Catalog
open scoped Classical BigOperators ENNReal
noncomputable section

theorem effective_core_outside_tape_exact {g : Graph} {os : List Offer}
    (ban : Finset Offer) (L n : ℕ) (e : HostEdge g)
    (hw : ∀ q∈(trimOffers os ban).toFinset,Eligible g q)
    (hn : n=0 ∨ n-1≤L) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    let C := physicalCatalog g (trimOffers os ban).toFinset hw
    let c := outsideSingleCall (os:=os) ban L e
    (Measure.pi (fun _ : Address Unit g (trimOffers os ban) L=>clockMeasure))
      {ω | ((callScan c n t).run ω).2=true} =
      ENNReal.ofReal (C.survive (C.depthHit n) e t) := by
  intro C c
  have H := physical_eager_probability hw n c
    (by simp [c,outsideSingleCall,supportedFocus,rootCall])
    (by simpa [c,outsideSingleCall,rootCall,History.empty] using hn)
    t ht
  rw [physicalTapePass,show c.focus={e} by rfl,Finset.prod_singleton,show c.parent=none by rfl] at H
  rw [H]
  exact tape_survival_root C n e t ht

#print axioms effective_core_outside_tape_exact
end
end JSP960.TrueFourCycle

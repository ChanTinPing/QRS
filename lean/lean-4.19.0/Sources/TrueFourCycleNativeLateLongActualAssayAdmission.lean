module

public import TrueFourCycleNativeLateLongJointOldAssay
public import TrueFourCycleNativeLateCheckedScopeAdmission
public import TrueFourCycleNativeLateLongKeyDecoder
@[expose] public section

/-! An actual old record passing the two constituent banks
is admitted to the single fixed chart, using the common
physical causal chronology rather than conditioning on a
favourable continuation. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram Set
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep J K : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

set_option maxHeartbeats 6500000 in
theorem actual_long_joined_old_assays_admit_fixed_stopped_cell
    [Fintype J] [Fintype K]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (q : ℕ) (hCap : q+q≤B) (hPos : 0<q)
    (Js : List (ScopedStage Root g os B Rep))
    (preplant : Finset Edge) (hOrig : seed⊆preplant) (enlarged : Finset ℕ)
    (assayBan : Finset Offer)
    (x : ScopeKeys g os B ban Rep→ℝ) (read : Finset (ScopeKeys g os B ban Rep))
    (cn : J→Call Root g os B) (cp : K→Call Root g os B)
    (dn : J→Call Unit g (trimOffers os assayBan) B)
    (dp : K→Call Unit g (trimOffers os assayBan) B)
    (an : J→Address Root g os B→ScopeKeys g os B ban Rep)
    (ap : K→Address Root g os B→ScopeKeys g os B ban Rep)
    (pn : J→ScopeKeys g os B ban Rep) (pp : K→ScopeKeys g os B ban Rep)
    (hNN : ∀ j l,j≠l→Disjoint (physicalCall (cn j)).focus (physicalCall (cn l)).focus)
    (hPP : ∀ j l,j≠l→Disjoint (physicalCall (cp j)).focus (physicalCall (cp l)).focus) :
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
    let trace := (U.run x).1
    let R := (U.queryProgram.run x).1
    let roots := range (fun j : Fin Js.length=>Js[j.val].root)
    let Ans := CatalogTape Root g os B×(Unit⊕Action (Call Root g os B) (Address Root g os B))
    let pin := Sum.elim pn pp
    let k := fun _ : J⊕K=>q-1
    let check := oldAssayExistCheck catalog nextCall (fun j=>k j+1) (Sum.elim an ap) pin
      (fun (z : Ans)=>decodedOldCallerLegal hinit enlarged preplant roots assayBan (Sum.elim dn dp) k z.1)
      (fun (z : Ans) _=>z.1)
    let G := ((scopedTimedHistory seed ban q Js).stopAtMarkerGuard guard []).readProgram
    Chronology P enlarged trace →
    extraSnapshot P preplant enlarged trace=∅ →
    (∀ a∈R,a∈read) →
    (∀ j,pn j∈R ∧ (physicalCall (cn j)).focus⊆seed ∧
      trimPhysicalReset assayBan B (cn j)=dn j ∧ (cn j).history.back.length<q ∧
      capturedAssayCheck catalog nextCall q (cn j) (an j) (pn j) trace (R.map (fun v=>(v,x v)))) →
    (∀ j,pp j∈R ∧ (physicalCall (cp j)).focus⊆preplant ∧
      trimPhysicalReset assayBan B (cp j)=dp j ∧ (cp j).history.back.length<q ∧
      Disjoint (physicalCall (cp j)).focus seed ∧
      capturedAssayCheck catalog nextCall q (cp j) (ap j) (pp j) trace (R.map (fun v=>(v,x v)))) →
    (∀ j,pin j∈read) ∧
      x∈stoppedScopeCell (recordCheckedProgram check [] G) read
        (fun z=>((∀ j,pin j∈z.1) ∧ z.2.2=true)) := by
  classical
  intro P guard U trace R roots Ans pin k check G hCh hZero hRead hN hP
  have hTrace : trace<+:mixedTrace P q (Js.map (fromScopedStage seed ban x)) :=
    true_answer_sweep_stop_is_prefix_of_physical_jobs hinit seed ban q Js guard x
  have hCa : Causal nextCall (roots,∅) trace := by
    obtain ⟨tail,hTail⟩ := hTrace
    apply (hTail.symm ▸ mixedTrace_causal P q _ (roots,∅) ?_).prefix
    intro T hT
    obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hT
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hJ
    exact ⟨⟨j,hj⟩,congrArg PhysicalTimedStage.root he⟩
  obtain ⟨hPins,hPass⟩ := joint_long_old_record_passes_one_checked_assay hinit seed preplant hOrig enlarged
    ban assayBan roots q hCap hPos trace hCh hCa hZero R x cn cp dn dp an ap pn pp hN hP hNN hPP
  refine ⟨fun j=>hRead (pin j) (hPins j),?_⟩
  exact stopped_answer_history_admits_checked_read_reservation seed ban q Js guard read x check
    (fun z=>∀ j,pin j∈z.1) hRead hPins hPass

end
end JSP960.TrueFourCycle


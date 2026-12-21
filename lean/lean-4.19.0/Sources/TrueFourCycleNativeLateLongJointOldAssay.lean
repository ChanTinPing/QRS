module

public import TrueFourCycleNativeLateOldMixedAssayBank
public import TrueFourCycleNativeLateDecodedRosterDensity
@[expose] public section

/-! The long chart uses a *single* simultaneous old test.
Named and ordinary callers share the same stopped tape,
enlarged chronology, and paid-weight integration. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep J K : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

theorem joint_long_old_record_passes_one_checked_assay
    [Fintype J] [Fintype K]
    (hinit : ∀ T∈os,Eligible g T)
    (orig preplant : Finset Edge) (hOrig : orig⊆preplant) (seen : Finset ℕ)
    (ban assayBan : Finset Offer)
    (roots : Set (Call Root g os B))
    (D : ℕ) (hD : D+D≤B) (hPos : 0<D)
    (trace : CatalogTape Root g os B)
    (hCh : Chronology (actualPresentation Root g os B hinit) seen trace)
    (hCa : Causal nextCall (roots,∅) trace)
    (hZero : extraSnapshot (actualPresentation Root g os B hinit) preplant seen trace=∅)
    (read : List (ScopeKeys g os B ban Rep)) (x : ScopeKeys g os B ban Rep→ℝ)
    (cn : J→Call Root g os B) (cp : K→Call Root g os B)
    (dn : J→Call Unit g (trimOffers os assayBan) B')
    (dp : K→Call Unit g (trimOffers os assayBan) B')
    (an : J→Address Root g os B→ScopeKeys g os B ban Rep)
    (ap : K→Address Root g os B→ScopeKeys g os B ban Rep)
    (pn : J→ScopeKeys g os B ban Rep) (pp : K→ScopeKeys g os B ban Rep)
    (hN : ∀ j,pn j∈read ∧ (physicalCall (cn j)).focus⊆orig ∧
      trimPhysicalReset assayBan B' (cn j)=dn j ∧ (cn j).history.back.length<D ∧
      capturedAssayCheck catalog nextCall D (cn j) (an j) (pn j) trace (read.map (fun v=>(v,x v))))
    (hP : ∀ j,pp j∈read ∧ (physicalCall (cp j)).focus⊆preplant ∧
      trimPhysicalReset assayBan B' (cp j)=dp j ∧ (cp j).history.back.length<D ∧
      Disjoint (physicalCall (cp j)).focus orig ∧
      capturedAssayCheck catalog nextCall D (cp j) (ap j) (pp j) trace (read.map (fun v=>(v,x v))))
    (hNN : ∀ j l,j≠l→Disjoint (physicalCall (cn j)).focus (physicalCall (cn l)).focus)
    (hPP : ∀ j l,j≠l→Disjoint (physicalCall (cp j)).focus (physicalCall (cp l)).focus) :
    let fuel := fun _ : J⊕K=>D-1+1
    let key := Sum.elim an ap
    let pin := Sum.elim pn pp
    let d := Sum.elim dn dp
    (∀ j,pin j∈read) ∧
      oldAssayExistCheck catalog nextCall fuel key pin
        (decodedOldCallerLegal hinit seen preplant roots assayBan d (fun _=>D-1))
        (fun z _=>z) (read.map (fun v=>(v,x v))) trace=true := by
  classical
  intro fuel key pin d
  have hFuel : D-1+1=D := by omega
  refine ⟨?_,?_⟩
  · rintro (j|j)
    · exact (hN j).1
    · exact (hP j).1
  · simp only [oldAssayExistCheck,decide_eq_true_eq]
    refine ⟨Sum.elim cn cp,⟨hCh,hCa,hZero,?_,?_⟩,?_⟩
    · exact old_named_and_private_foci_joint_disjoint orig cn cp
        (fun j=>(hN j).2.1) (fun j=>(hP j).2.2.2.2.1) hNN hPP
    · rintro (j|j)
      · refine ⟨(hN j).2.2.1,?_,((hN j).2.1).trans hOrig⟩
        have h := (hN j).2.2.2.1
        change D-1+1+(cn j).history.back.length≤B+1
        omega
      · refine ⟨(hP j).2.2.1,?_,(hP j).2.1⟩
        have h := (hP j).2.2.2.1
        change D-1+1+(cp j).history.back.length≤B+1
        omega
    · have h := old_named_and_private_checked_assays_join catalog nextCall
        (fun _=>D) (fun _=>D) cn cp an ap pn pp trace (read.map (fun v=>(v,x v)))
        (fun j=>(hN j).2.2.2.2) (fun j=>(hP j).2.2.2.2.2)
      have hF : fuel=Sum.elim (fun _ : J=>D) (fun _ : K=>D) := by
        funext i
        cases i <;> exact hFuel
      rw [hF]
      exact h

end
end JSP960.TrueFourCycle


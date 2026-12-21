module

public import TrueFourCycleNativeLateActualAssayCheck
@[expose] public section

/-! The fixed old roster is checked on the exact physical stopped
cell. Caller histories may vary (existential quantifier over a
finite roster of all calls), but cut-row identities are fixed by
the decoded plan. The check does not inspect any unread clock. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep J : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _
local instance : DecidableEq (RealKeys os Rep) := Classical.decEq _

def oldAssayExistCheck {Q O C Ans : Type*} [DecidableEq Q] [Fintype J]
    (cat : C→List O) (next : O→C)
    (fuel : J→ℕ) (key : J→O→Q) (mark : J→Q)
    (legal : Ans→(J→C)→Prop) (trace : Ans→J→List (Action C O))
    (R : List (Q×ℝ)) (a : Ans) : Bool := by
  classical
  exact decide (∃ c : J→C,legal a c ∧ pairedOldChecks cat next fuel c key mark (trace a) R=true)

theorem measurable_old_assay_exist_check {Q O C Ans : Type*} [DecidableEq Q] [Fintype J]
    [Countable C] [Fintype O]
    (cat : C→List O) (next : O→C)
    (fuel : J→ℕ) (key : J→O→Q) (mark : J→Q)
    (legal : Ans→(J→C)→Prop) (trace : Ans→J→List (Action C O))
    (L : List Q) (a : Ans) :
    MeasurableSet {x : Q→ℝ | oldAssayExistCheck cat next fuel key mark legal trace
      (L.map (fun p=>(p,x p))) a=true} := by
  classical
  letI : Countable (J→C) := inferInstance
  have hE : {x : Q→ℝ | oldAssayExistCheck cat next fuel key mark legal trace
      (L.map (fun p=>(p,x p))) a=true} =
    ⋃ c : {c : J→C // legal a c}, {x : Q→ℝ |
      pairedOldChecks cat next fuel c.val key mark (trace a) (L.map (fun p=>(p,x p)))=true} := by
    ext x
    simp only [oldAssayExistCheck,decide_eq_true_eq,mem_setOf_eq,mem_iUnion,Subtype.exists,exists_prop]
  rw [hE]
  exact MeasurableSet.iUnion fun c=>pairedOldChecks_measurable_on_fixed_word cat next fuel c.val key mark (trace a) L

def decodedOldCallerLegal
    (hinit : ∀ T∈os,Eligible g T) (seen : Finset ℕ) (seed : Finset Edge)
    (roots : Set (Call Root g os B)) (ban : Finset Offer)
    (d : J→Call Unit g (trimOffers os ban) B') (k : J→ℕ)
    (full : CatalogTape Root g os B) (c : J→Call Root g os B) : Prop :=
  let P := actualPresentation Root g os B hinit
  Chronology P seen full ∧ Causal P.next (roots,∅) full ∧ extraSnapshot P seed seen full=∅ ∧
    (∀ j l,j≠l→Disjoint (physicalCall (c j)).focus (physicalCall (c l)).focus) ∧
    ∀ j,trimPhysicalReset ban B' (c j)=d j ∧ (k j+1)+(c j).history.back.length≤B+1 ∧
      (physicalCall (c j)).focus⊆seed

set_option maxHeartbeats 6000000 in
theorem actual_decoded_roster_checked_old_density
    [Fintype Root] [Fintype Rep] [Fintype J]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (hLen : 0<B)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none)
    (hCap : ∀ J∈Js,D+J.root.history.back.length≤B)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (preplant : Finset Edge) (enlargedSeen : Finset ℕ)
    (roots : Set (Call Root g os B))
    (hEnlarged : within enlargedSeen g.toFinset=preplant)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆preplant)
    (assayBan : Finset Offer) (hAssay : ∀ T∈os,T∈assayBan↔faceEdges T⊆preplant)
    (hAssayInternal : ∀ T∈assayBan,faceEdges T⊆preplant)
    (read : Finset (ScopeKeys g os B ban Rep))
    (accept : List (ScopeKeys g os B ban Rep) ×
      (List (Action (Call Root g os B) (Address Root g os B))×
        (Unit⊕Action (Call Root g os B) (Address Root g os B)))→Prop)
    (pin : J→ScopeKeys g os B ban Rep) (hPin : ∀ j,pin j∈read)
    (key : J↪RealKeys os Rep) (hKey : ∀ j,scopedReplayClockPhysical ban (pin j)=key j)
    (hKeyGone : ∀ j,(key j).1.val∈assayBan)
    (dummy : freeIndices key)
    (pick : J→Offer→Rep)
    (addr : J→Address Root g os B→ScopeKeys g os B ban Rep)
    (hAddr : ∀ j a,scopedReplayClockPhysical ban (addr j a)=(a.2,pick j a.2.val))
    (d : J→Call Unit g (trimOffers os assayBan) B') (k : J→ℕ)
    (κ : ℝ) (β : ℝ≥0∞)
    (hPrice : ∀ j,∀ t∈Icc (0:ℝ) 1,callMass (d j) (k j+1) t≤β*weightENN κ t) :
    let Ans := List (Action (Call Root g os B) (Address Root g os B))×
      (Unit⊕Action (Call Root g os B) (Address Root g os B))
    let check :=
      oldAssayExistCheck catalog nextCall (fun j=>k j+1) addr pin
        (fun (z : Ans)=>decodedOldCallerLegal hinit enlargedSeen preplant roots assayBan d k z.1)
        (fun (z : Ans) _=>z.1)
    let P := actualPresentation Root g os B hinit
    let G₀ := ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard
      (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []).readProgram
    let G := recordCheckedProgram check [] G₀
    let pass := fun z=>(accept (z.1,z.2.1) ∧ (∀ j,pin j∈z.1)) ∧ z.2.2=true
    let w (u : J→ℝ) := β^(Fintype.card J)*∏ j,weightENN κ (u j)
    let box := {u : J→ℝ | ∀ j,u j∈Icc (0:ℝ) 1}
    Measure.map (fun x : ({o : ScopeKeys g os B ban Rep // o∈read}→ℝ)=>fun j=>x ⟨pin j,hPin j⟩)
      ((Measure.pi (fun _ : {o : ScopeKeys g os B ban Rep // o∈read}=>clockMeasure)).restrict
        (stoppedScopeLocal G read pass))≤
      (PriorityClockLaw.clockMeasure clockMeasure).withDensity (fun u=>if u∈box then w u else ⊤) := by
  classical
  intro Ans check P G₀ G pass w box
  let first := fun z : List (ScopeKeys g os B ban Rep)×Ans=>accept z ∧ ∀ j,pin j∈z.1
  have hCheck (L : List (ScopeKeys g os B ban Rep)) (a : Ans) :
      MeasurableSet {x : ScopeKeys g os B ban Rep→ℝ | check (L.map (fun p=>(p,x p))) a=true} :=
    measurable_old_assay_exist_check catalog nextCall _ addr pin _ _ L a
  exact actual_geometry_checked_pin_density_of_readable_positive_assays hinit seed seen ban D Js hLen
    hRoot hWord hCap hCanon hAll hBan preplant enlargedSeen roots hEnlarged hRoots assayBan hAssay
    hAssayInternal read check hCheck first pin hPin key hKey hKeyGone dummy pick d k κ β hPrice
      (fun x hx=>by
        have hh := (checked_read_scope_accept_iff G₀ check read first _).mp hx
        intro j
        change pin j∈(G.run (fun q=>x (scopedReplayClockPhysical ban q))).1
        rw [show G=recordCheckedProgram check [] G₀ from rfl,recordCheckedProgram_same_reads]
        exact hh.1.2.2 j)
      (fun x _ hx=>by
        let phy : ScopeKeys g os B ban Rep→ℝ := fun q=>x (scopedReplayClockPhysical ban q)
        let R := G₀.run phy
        have hh := (checked_read_scope_accept_iff G₀ check read first phy).mp hx
        have hPass := hh.2
        change check (R.1.map (fun p=>(p,phy p))) R.2=true at hPass
        have hs : ∃ c : J→Call Root g os B,
            decodedOldCallerLegal hinit enlargedSeen preplant roots assayBan d k R.2.1 c ∧
            pairedOldChecks catalog nextCall (fun j=>k j+1) c addr pin (fun _=>R.2.1)
              (R.1.map (fun p=>(p,phy p)))=true := by
          simpa only [check,oldAssayExistCheck,decide_eq_true_eq] using hPass
        obtain ⟨c,hLegal,hPaid⟩ := hs
        obtain ⟨hCh,hCa,hZero,hDis,hRows⟩ := hLegal
        refine ⟨R.2.1,c,hCh,hCa,hZero,hDis,?_⟩
        intro j
        refine ⟨(hRows j).1,(hRows j).2.1,(hRows j).2.2,?_⟩
        have hPaidJ := pairedOldChecks_actual_assays_of_pass catalog nextCall (fun j=>k j+1) c addr pin
          (fun _=>R.2.1) R.1 phy hPaid j
        change pin j∈R.1 ∧ _ at hPaidJ
        have hG : phy∘addr j=fun a : Address Root g os B=>x (a.2,pick j a.2.val) := by
          funext a
          change x (scopedReplayClockPhysical ban (addr j a))=_
          rw [hAddr]
        have hT : phy (pin j)=x (key j) := congrArg x (hKey j)
        rw [hG,hT] at hPaidJ
        exact ⟨hPaidJ.2.1,hPaidJ.2.2.1⟩)

end
end JSP960.TrueFourCycle

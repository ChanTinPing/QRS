module

public import TrueFourCycleNativeActualOldDensityCompiled
public import TrueFourCycleNativeLateStageOldPins
@[expose] public section

/-! Density of the actual stopped clock cell from certified positive
assays. No raw-depth condition is imposed on the unqueried suffix of
any pinned completion. On a cell realized by a good original sweep,
the necessary positive assays are replayed from old slots alone. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram MeasureTheory Set JSP960.BookPrivateCavity
open scoped List ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep J : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _
local instance : DecidableEq (RealKeys os Rep) := Classical.decEq _

set_option maxHeartbeats 4400000 in
theorem actual_geometry_stopped_pin_density_of_readable_positive_assays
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
    (pick : J→Offer→Rep) (d : J→Call Unit g (trimOffers os assayBan) B') (k : J→ℕ)
    (κ : ℝ) (β : ℝ≥0∞)
    (hPrice : ∀ j,∀ t∈Icc (0:ℝ) 1,callMass (d j) (k j+1) t≤β*weightENN κ t) :
    let P := actualPresentation Root g os B hinit
    let G := ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard
      (sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)) []).readProgram
    (∀ x : RealKeys os Rep→ℝ,
      (fun q=>x (scopedReplayClockPhysical ban q))∈stoppedScopeCell G read accept →
      ∀ j,pin j∈(G.run (fun q=>x (scopedReplayClockPhysical ban q))).1) →
    (∀ x : RealKeys os Rep→ℝ,Function.Injective x →
      (fun q=>x (scopedReplayClockPhysical ban q))∈stoppedScopeCell G read accept →
      ∃ (full : CatalogTape Root g os B) (c : J→Call Root g os B),
      Chronology P enlargedSeen full ∧ Causal P.next (roots,∅) full ∧
      extraSnapshot P preplant enlargedSeen full=∅ ∧
      (∀ j l,j≠l→Disjoint (physicalCall (c j)).focus (physicalCall (c l)).focus) ∧
      ∀ j,trimPhysicalReset assayBan B' (c j)=d j ∧
      (k j+1)+(c j).history.back.length≤B+1 ∧ (physicalCall (c j)).focus⊆preplant ∧
      let p := fun a : Address Root g os B=>x (a.2,pick j a.2.val)
      let assay := timed p catalog nextCall (k j+1) (c j) (x (key j))
      assay.1⊆full ∧ assay.2=true) →
    let ω : (J→ℝ)→ℝ≥0∞ := fun u=>β^(Fintype.card J)*∏ j,weightENN κ (u j)
    let box := {u : J→ℝ | ∀ j,u j∈Icc (0:ℝ) 1}
    Measure.map (fun x : ({o : ScopeKeys g os B ban Rep // o∈read}→ℝ)=>fun j=>x ⟨pin j,hPin j⟩)
      ((Measure.pi (fun _ : {o : ScopeKeys g os B ban Rep // o∈read}=>clockMeasure)).restrict
        (stoppedScopeLocal G read accept))≤
      (PriorityClockLaw.clockMeasure clockMeasure).withDensity (fun u=>if u∈box then ω u else ⊤) := by
  classical
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  intro P G hKnown hActual ω box
  obtain ⟨hG,hTrace,hNoAlias⟩ := actual_geometry_stop_fibers_and_clean_raw_owner hinit seed seen ban D Js
    hLen hRoot hWord hCap hCanon hAll hBan
  let w := fun u : J→ℝ=>if u∈box then ω u else ⊤
  let w' := fun u : J→ℝ=>if Function.Injective u then w u else ⊤
  refine (actual_stopped_read_pin_density_of_exact_slices clockMeasure (scopedReplayClockPhysical ban)
    G hG hTrace hNoAlias read accept pin hPin key hKey hKnown w' ?_).trans_eq
      (withDensity_overwrites_bad_pin_ties_irrelevant clockMeasure w)
  intro u
  by_cases hu : Function.Injective u
  · rw [show w' u=w u from ite_eq_left hu]
    by_cases hBox : u∈box
    · rw [show w u=ω u from ite_eq_left hBox]
      let A := {z : freeIndices key→ℝ |
        (fun o=>overwritePinned key u z (scopedReplayClockPhysical ban o))∈stoppedScopeCell G read accept}
      let A' := {z∈A | Function.Injective (overwritePinned key u z)}
      have hEq : (PriorityClockLaw.clockMeasure clockMeasure) A =
          (PriorityClockLaw.clockMeasure clockMeasure) A' := by
        apply measure_congr
        exact (physical_pins_ae_injective_completion clockMeasure key u hu).mono fun z h =>
          show z ∈ A ↔ z ∈ A ∧ Function.Injective (overwritePinned key u z) from
            ⟨fun hz => ⟨hz, h⟩, And.left⟩
      change (PriorityClockLaw.clockMeasure clockMeasure) A≤_
      rw [hEq]
      refine (genuine_clean_old_section_with_variable_call_histories hinit enlargedSeen preplant roots hCanon
        hEnlarged hRoots assayBan hAssay hAssayInternal key dummy u hKeyGone pick d k u A'
        (fun z hz=>by
          obtain ⟨full,c,hCh,hCa,hZero,hPair,hRows⟩ := hActual (overwritePinned key u z) hz.2 hz.1
          refine ⟨full,c,hCh,hCa,hZero,hPair,?_⟩
          intro j
          obtain ⟨hD,hCap,hFocus,hRead⟩ := hRows j
          have hc : overwritePinned key u z (key j)=u j :=
            overwritePinned_at_pinned_coordinate key u z j
          simp only [hc] at hRead
          refine ⟨hD,hCap,hFocus,?_,hRead⟩
          intro a b he
          exact congrArg Prod.fst (hz.2 he))).trans ?_
      exact (Finset.prod_le_prod (fun j _=>hPrice j (u j) (hBox j))).trans
        (by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ])
    · rw [show w u=⊤ from ite_eq_right hBox]
      exact le_top
  · rw [show w' u=⊤ from ite_eq_right hu]
    exact le_top

end
end JSP960.TrueFourCycle


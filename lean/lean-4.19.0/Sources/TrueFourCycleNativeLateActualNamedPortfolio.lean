module

public import TrueFourCycleNativeLateNamedCoverage
public import TrueFourCycleNativeLateActualNamedScope
public import TrueFourCycleNativeLateIndexedAssay
@[expose] public section

/-! The actual old named-clock portfolio with positive assays
checked on the literal read record. The unused side of the
open core has not even been eagerly read by any old phase.
This output can serve as the named portion of a mixed fixed
chart likelihood rather than merely as a geometric rectangle. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B L : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

set_option maxHeartbeats 6000000 in
theorem true_open_cone_stopped_old_named_assays_and_unread_new_named
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i) (hLength : 2≤L)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (ScopedStage Root g os B Rep)) (mode : Fin Js.length→Option Bool)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,(τ j).val=T)
    (hCore' : ∀ j,faceEdges (τ j).val⊆seed)
    (hRoot : ∀ j : Fin Js.length,(physicalCall Js[j.val].root).focus⊆seed)
    (hMode : ∀ j : Fin Js.length,
      (physicalCall Js[j.val].root).focus⊆{coneInitialPort v vs (mode j)})
    (x : ScopeKeys g os B ban Rep→ℝ)
    (hRaw : ∀ j : Fin Js.length,¬RawReach (x∘scopedStageClock seed ban Js[j.val]) catalog nextCall D
      Js[j.val].root Js[j.val].horizon) :
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := scopedCatalogueAnswerHistory catalog seed ban D Js
    let G := U.stopAtMarkerGuard guard []
    let oldTrace := (G.run x).1
    let K := (G.queryProgram.run x).1
    ∃ (W old skip : Finset (Fin L)) (pick : old→Fin Js.length) (mark : old→Fin L),
      let oldPins := Finset.univ.image mark
      let fresh := Finset.univ\(W∪skip)
      oldPins⊆W ∧ Disjoint oldPins fresh ∧ oldPins.card=old.card ∧
      (Finset.univ\(oldPins∪fresh)).card≤2*(9*Js.length+2) ∧
      (∀ i : old,∃ c o,
        (o : Address Root g os B).2=τ (mark i) ∧
        (physicalCall c).parent=some (τ i.val).val ∧
        (physicalCall c).focus=coneIncomingCharge v vs ((mode (pick i)).getD false) i.val ∧
        let key := scopedStageClock seed ban Js[(pick i).val]
        key o∈K ∧ capturedAssayCheck catalog nextCall D c key (key o) oldTrace
          (K.map (fun z=>(z,x z)))) ∧
      (∀ i j : old,i≠j →
        Disjoint (coneIncomingCharge v vs ((mode (pick i)).getD false) i.val)
          (coneIncomingCharge v vs ((mode (pick j)).getD false) j.val)) ∧
      (∀ i∈fresh,∀ rep : Rep,((Sum.inl (τ i),rep) : ScopeKeys g os B ban Rep)∉K) ∧
      (∀ i∈fresh,∀ b : Bool,∀ a∈coneIncomingCharge v vs b i,
        ∀ T∈os,a∈faceEdges T → ¬faceEdges T⊆seed →
        ∀ c o,Action.read c o∈oldTrace → (o : Address Root g os B).2.val≠T) := by
  classical
  intro P guard U G oldTrace K
  let J := Js.map (fromScopedStage seed ban x)
  let toStage : Fin J.length→Fin Js.length := Fin.cast (List.length_map _)
  let hMode' (j : Fin J.length) := mode (toStage j)
  have hAt (j : Fin J.length) : J[j.val]=fromScopedStage seed ban x Js[(toStage j).val] :=
    List.getElem_map (fromScopedStage seed ban x)
  have hRoots (j : Fin J.length) : (physicalCall J[j.val].root).focus⊆seed := by
    rw [hAt]
    exact hRoot (toStage j)
  have hModes (j : Fin J.length) :
      (physicalCall J[j.val].root).focus⊆{coneInitialPort v vs (hMode' j)} := by
    rw [hAt]
    exact hMode (toStage j)
  have hRaw' (j : Fin J.length) : ¬RawReach J[j.val].get catalog nextCall D
      J[j.val].root J[j.val].cutoff := by
    rw [hAt]
    exact hRaw (toStage j)
  have hPre : oldTrace<+:mixedTrace P D J :=
    true_answer_sweep_stop_is_prefix_of_physical_jobs hinit seed ban D Js guard x
  have hClean0 : extraSnapshot P seed seen []=∅ := by
    simp [P,extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
  have hClean : extraSnapshot P seed seen oldTrace=∅ :=
    U.markerGuard_all_available_prefixes_good (fun ys=>extraSnapshot P seed seen ys=∅)
      x [] hClean0 List.prefix_rfl
  obtain ⟨W,old,skip,pick,mark,hOld,hW,hSkip,hMark,hInj,hPay,hDis,hNamed,hLate⟩ :=
    actual_mixed_stopped_cone_has_distinct_positive_old_assays_and_unread_late_ports hinit v vs hv
      hLength (fun j=>(τ j).val) hτ D J hMode' seen seed hCanon hAll hCore hCore' hRoots hModes hRaw'
      oldTrace hPre hClean
  obtain ⟨hOldW,hDN,hCard,hMiss⟩ := repicked_old_named_and_fresh_cover_the_link W old skip hOld hW
    (fun j=>(τ j).val) mark hMark hInj
  have hLen : J.length=Js.length := List.length_map _
  let fresh := Finset.univ\(W∪skip)
  have hOutside (i : Fin L) (hi : i∈fresh) : i∉W ∧ i∉skip := by
    have h := (Finset.mem_sdiff.mp hi).2
    exact ⟨fun hI=>h (Finset.mem_union_left _ hI),fun hI=>h (Finset.mem_union_right _ hI)⟩
  refine ⟨W,old,skip,toStage∘pick,mark,hOldW,hDN,hCard,hMiss.trans ?_,?_,hDis,?_,?_⟩
  · rw [←hLen]
    exact Nat.mul_le_mul_left _ hSkip
  · intro i
    obtain ⟨c,o,hO,hPar,hFocus,hInv,_,_⟩ := hPay i
    exact ⟨c,o,Subtype.ext hO,hPar,hFocus,
      indexed_actual_cut_row_has_read_only_positive_assay hinit seed ban D x Js guard (toStage (pick i)) c o
        (hRaw _) hInv⟩
  · intro i hi
    exact true_answer_sweep_unread_named_type_if_not_a_physical_read seed ban D Js guard x
      (τ i) (hNamed i (hOutside i hi).1 (hOutside i hi).2)
  · intro i hi
    exact hLate i (hOutside i hi).1 (hOutside i hi).2

end
end JSP960.TrueFourCycle

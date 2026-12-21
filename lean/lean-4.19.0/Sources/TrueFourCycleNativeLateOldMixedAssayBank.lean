module

public import TrueFourCycleNativeLateOldRosterDecodedReset
public import TrueFourCycleNativeLateDecodedRosterDensity
public import TrueFourCycleNativeLateActualNamedPortfolio
@[expose] public section

/-! One jointly priceable old bank. Named assays use original
core foci; ordinary paid assays use two born resources. They
therefore cannot share a focus, and their pin keys are distinct
because named and ordinary physical types lie on opposite sides
of the original core ban. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B B' : ℕ}

theorem clean_old_private_caller_focus_disjoint_original_core
    (hinit : ∀ T∈os,Eligible g T)
    {seed : Finset Edge} {seen : Finset ℕ}
    {xs ys : CatalogTape Root g os B} {roots : Set (Call Root g os B)}
    (h : Chronology (actualPresentation Root g os B hinit) seen xs)
    (hc : Causal nextCall (roots,∅) xs) (hSub : ys⊆xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen xs=∅)
    (r : Call Root g os B) (hr : (physicalCall r).focus⊆seed) (hRword : r.history.back=[])
    (hLocal : Causal nextCall ({r},∅) ys)
    (hDepth : ∀ c o,Action.invoke c o∈ys→c.history.back.length<B)
    (c : Call Root g os B) (o : Address Root g os B) (ho : Action.read c o∈ys)
    (hw : ordinaryPrivateTail ban c.history.back≠[]) :
    Disjoint (physicalCall c).focus seed := by
  classical
  obtain ⟨i,hi⟩ := (actual_clean_caller_has_canonical_word hinit h hc hSub hCanon hAll
    hRoots ban hBan hClean r hr hRword hLocal hDepth c o ho).2 hw
  apply Finset.disjoint_left.mpr
  intro e he hs
  rw [hi] at he
  rcases Finset.mem_insert.mp he with rfl|he
  · exact BirthLog.bornEdge_not_seed _ i false hs
  · obtain rfl := Finset.mem_singleton.mp he
    exact BirthLog.bornEdge_not_seed _ i true hs

theorem native_named_old_reset_is_root_of_its_decoded_port
    (assayBan : Finset Offer) (c : Call Root g os B) (H : Finset (HostEdge g))
    (p : OfferType os) (hp : c.parent=some p) (hGone : p.val∈assayBan)
    (hFocus : c.focus=H) :
    trimPhysicalReset assayBan B' c=rootCall () H := by
  classical
  simp [trimPhysicalReset,trimPhysicalParent,rootCall,hp,hGone,hFocus]

section Join
variable {J K : Type*}

theorem old_named_and_private_foci_joint_disjoint
    (seed : Finset Edge) (named : J→Call Root g os B) (privateRow : K→Call Root g os B)
    (hName : ∀ j,(physicalCall (named j)).focus⊆seed)
    (hPriv : ∀ k,Disjoint (physicalCall (privateRow k)).focus seed)
    (hNN : ∀ i j,i≠j→Disjoint (physicalCall (named i)).focus (physicalCall (named j)).focus)
    (hPP : ∀ i j,i≠j→Disjoint (physicalCall (privateRow i)).focus (physicalCall (privateRow j)).focus) :
    ∀ i j : J⊕K,i≠j→
      Disjoint (physicalCall (Sum.elim named privateRow i)).focus
        (physicalCall (Sum.elim named privateRow j)).focus := by
  rintro (i|i) (j|j) h
  · exact hNN i j (fun he=>h (congrArg Sum.inl he))
  · exact (hPriv j).symm.mono_left (hName i)
  · exact (hPriv i).mono_right (hName j)
  · exact hPP i j (fun he=>h (congrArg Sum.inr he))

theorem old_named_and_private_raw_pin_map_is_injective
    (ban : Finset Offer) (np : J→RealKeys os Rep) (pp : K→RealKeys os Rep)
    (hN : Function.Injective (Prod.fst∘np)) (hP : Function.Injective (Prod.fst∘pp))
    (hN' : ∀ i,(np i).1.val∈ban) (hP' : ∀ i,(pp i).1.val∉ban) :
    Function.Injective (Sum.elim np pp) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hN (congrArg Prod.fst h))
  · exact (hP' j ((congrArg (fun u : RealKeys os Rep=>u.1.val) h) ▸ hN' i)).elim
  · exact (hP' i ((congrArg (fun u : RealKeys os Rep=>u.1.val) h).symm ▸ hN' j)).elim
  · exact congrArg Sum.inr (hP (congrArg Prod.fst h))

theorem old_named_and_private_checked_assays_join
    {Q O C : Type*} [DecidableEq Q] [Fintype J] [Fintype K]
    (cat : C→List O) (next : O→C)
    (fuelN : J→ℕ) (fuelP : K→ℕ) (callN : J→C) (callP : K→C)
    (keyN : J→O→Q) (keyP : K→O→Q) (markN : J→Q) (markP : K→Q)
    (old : List (Action C O)) (R : List (Q×ℝ))
    (hN : ∀ j,capturedAssayCheck cat next (fuelN j) (callN j) (keyN j) (markN j) old R)
    (hP : ∀ j,capturedAssayCheck cat next (fuelP j) (callP j) (keyP j) (markP j) old R) :
    pairedOldChecks cat next (Sum.elim fuelN fuelP) (Sum.elim callN callP)
      (Sum.elim keyN keyP) (Sum.elim markN markP) (fun _=>old) R=true := by
  classical
  simp only [pairedOldChecks,decide_eq_true_eq]
  rintro (j|j)
  · exact hN j
  · exact hP j

end Join
end
end JSP960.TrueFourCycle


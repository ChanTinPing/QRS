module

public import TrueFourCycleCompressedGateSupport
@[expose] public section

/-! A passive seed disjoint from the actual connecting gates has a
separate physical type roster along the visited ledger, even if it
uses the same raw hybrid array by its name. Eager contacts are checked
without supposing that either is invoked. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {m : ℕ} {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

def passiveBasinIsolated (L : BirthLog m) (offers : Finset Offer) (a : Edge) : Prop :=
  ∀ T ∈ offers, L.asEnrollment.admitted T → ¬ L.asEnrollment.birthFace T →
    ∀ e ∈ faceEdges T, ¬ registryAncestor L e a

theorem isolated_basin_admitted_face (L : BirthLog m) (offers : Finset Offer) {a : Edge}
    (hIso : passiveBasinIsolated L offers a)
    {T : Offer} (hT : T ∈ offers) (hAd : L.asEnrollment.admitted T)
    {e : Edge} (he : e ∈ faceEdges T) (hB : registryAncestor L e a) :
    ∀ f ∈ faceEdges T, registryAncestor L f a := by
  have hn : L.asEnrollment.birthFace T := by
    by_contra h
    exact hIso T hT hAd h e he hB
  obtain ⟨b,hB'⟩ := registryAncestor_ordinary_birth_face L hn
  have heq : a = b := registryAncestor_unique L hB (hB' e he)
  exact heq.symm ▸ hB'

def basinFocus (P : Presentation O C g os) (L : BirthLog m) (a : Edge) (c : C) : Prop :=
  ∀ e ∈ (P.data c).focus, registryAncestor L e a

theorem passive_basin_retained_in_entire_job (P : Presentation O C g os) (k : ℕ)
    (J : MixedJob O C V) (L : BirthLog m) (offers : Finset Offer) (a : Edge)
    (hIso : passiveBasinIsolated L offers a) (hRoot : basinFocus P L a J.root)
    (hReg : ∀ c o, Action.invoke c o ∈ mixedJobTrace P k J →
      o ∈ P.catalog c ∧ P.kind o ∈ offers ∧ L.asEnrollment.admitted (P.kind o)) :
    (∀ c o, Action.read c o ∈ mixedJobTrace P k J → basinFocus P L a c) ∧
      (∀ c o, Action.invoke c o ∈ mixedJobTrace P k J → basinFocus P L a c) := by
  let init : Ready C O := ({c | c = J.root},∅)
  have hStart : J.root ∈ init.1 := rfl
  have hC := timed_causal J.get P.catalog P.next k J.root J.cutoff init hStart
  apply hC.good_callers
  · refine ⟨?_,by simp [init]⟩
    intro c hc
    change c = J.root at hc
    exact hc.symm ▸ hRoot
  · intro c o ho hc
    obtain ⟨hCat,hOff,hAd⟩ := hReg c o ho
    obtain ⟨e,he,heT⟩ := (P.sound c o hCat).2.2
    have hAll := isolated_basin_admitted_face L offers hIso hOff hAd
      (mem_faceEdges.mpr heT) (hc e he)
    intro f hf
    rw [P.childFocus c o hCat] at hf
    apply hAll f
    exact (Finset.mem_sdiff.mp hf).1

theorem passive_active_no_shared_eager_type
    (P : Presentation O C g os) (offers : Finset Offer)
    {seen : Finset ℕ} {xs : List (Action C O)} (hCh : Chronology P seen xs)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (seed : Finset Edge) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hOff : ∀ T ∈ os, T ∈ offers)
    {c d : C} {u v : O}
    (hu : Action.read c u ∈ xs) (hv : Action.read d v ∈ xs)
    {a b e f : Edge} (hne : a ≠ b)
    (he : e ∈ (P.data c).focus) (hf : f ∈ (P.data d).focus)
    (heFace : e ∈ faceEdges (P.kind u)) (hfFace : f ∈ faceEdges (P.kind v)) :
    let L := hCh.birthLog P hHost hCanon hSeed
    passiveBasinIsolated L offers a → registryAncestor L e a → registryAncestor L f b →
      P.kind u ≠ P.kind v := by
  dsimp only
  let L := hCh.birthLog P hHost hCanon hSeed
  intro hIso hBE hBF hSame
  have heNe : e ≠ f := by
    intro heq
    exact hne (registryAncestor_unique L hBE (heq.symm ▸ hBF))
  have heKnown := hCh.read_focus_known_at_end P hu
  have hfKnown := hCh.read_focus_known_at_end P hv
  have hX := heKnown.2 e he
  have hY := hfKnown.2 f hf
  have hAll : faceVerts (P.kind v) ⊆ advance P seen xs :=
    two_focus_resources_enroll_face (hSame ▸ heFace) hfFace heNe hX.1 hX.2 hY.1 hY.2
  have hE : L.enrolled = advance P seen xs := hCh.birthLog_enrolled P hHost hCanon hSeed
  have hTV := (P.sound d v hfKnown.1).1
  have hA : L.asEnrollment.admitted (P.kind v) :=
    ⟨L.known_face_registered _ (hHost _ hTV) (hE.symm ▸ hAll),hEnabled _ hTV⟩
  have hStay := isolated_basin_admitted_face L offers hIso (hOff _ hTV) hA
    (hSame ▸ heFace) hBE f hfFace
  exact hne (registryAncestor_unique L hStay hBF)

end
end JSP960.TrueFourCycle


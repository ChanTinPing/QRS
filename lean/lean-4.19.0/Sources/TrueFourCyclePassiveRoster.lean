module

public import TrueFourCycleInitialEndpointModes
@[expose] public section

/-! Fix a true isolated passive seed in the combined geometry. Its
complete observed eager roster has no physical clock type in common
with a sweep starting outside that basin. This is a pathwise clean
certificate, not a conditional independence assertion after observing
the clean event. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

variable {m : ℕ} {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

def avoidsBasinFocus (P : Presentation O C g os) (L : BirthLog m) (a : Edge) (c : C) : Prop :=
  ∀ f ∈ (P.data c).focus, ¬ registryAncestor L f a

theorem isolated_basin_excluded_from_entire_job (P : Presentation O C g os) (k : ℕ)
    (J : MixedJob O C V) (L : BirthLog m) (offers : Finset Offer) (a : Edge)
    (hIso : passiveBasinIsolated L offers a) (hRoot : avoidsBasinFocus P L a J.root)
    (hReg : ∀ c o, Action.invoke c o ∈ mixedJobTrace P k J →
      o ∈ P.catalog c ∧ P.kind o ∈ offers ∧ L.asEnrollment.admitted (P.kind o)) :
    (∀ c o, Action.read c o ∈ mixedJobTrace P k J → avoidsBasinFocus P L a c) ∧
      (∀ c o, Action.invoke c o ∈ mixedJobTrace P k J → avoidsBasinFocus P L a c) := by
  let init : Ready C O := ({c | c = J.root},∅)
  have hStart : J.root ∈ init.1 := rfl
  have hC := timed_causal J.get P.catalog P.next k J.root J.cutoff init hStart
  apply hC.good_callers
  · refine ⟨?_,by simp [init]⟩
    intro c hc
    change c = J.root at hc
    exact hc.symm ▸ hRoot
  · intro c o ho hc f hf hA
    obtain ⟨hCat,hOff,hAd⟩ := hReg c o ho
    obtain ⟨e,he,heT⟩ := (P.sound c o hCat).2.2
    rw [P.childFocus c o hCat] at hf
    have heR := isolated_basin_admitted_face L offers hIso hOff hAd
      (Finset.mem_sdiff.mp hf).1 hA e (mem_faceEdges.mpr heT)
    exact hc e he heR

theorem actual_passive_active_job_read_kind_disjoint
    (P : Presentation O C g os) (k : ℕ) (offers : Finset Offer)
    (Js : List (MixedJob O C V)) (Passive Active : MixedJob O C V)
    (hPas : Passive ∈ Js) (hAct : Active ∈ Js)
    (seen : Finset ℕ) (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2)
    (seed : Finset Edge) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) (hOff : ∀ T ∈ os, T ∈ offers)
    (a : Edge) :
    let hCh := mixedTrace_chronology P k Js seen hSeen
    let L := hCh.birthLog P hHost hCanon hSeed
    passiveBasinIsolated L offers a →
    basinFocus P L a Passive.root → avoidsBasinFocus P L a Active.root →
    List.Disjoint ((reads (mixedJobTrace P k Passive)).map P.kind)
      ((reads (mixedJobTrace P k Active)).map P.kind) := by
  dsimp only
  let hCh := mixedTrace_chronology P k Js seen hSeen
  let L := hCh.birthLog P hHost hCanon hSeed
  intro hIso hPRoot hARoot
  have hE : L.enrolled = advance P seen (mixedTrace P k Js) :=
    hCh.birthLog_enrolled P hHost hCanon hSeed
  have hReg (J : MixedJob O C V) (hJ : J ∈ Js) (c : C) (o : O)
      (ho : Action.invoke c o ∈ mixedJobTrace P k J) :
      o ∈ P.catalog c ∧ P.kind o ∈ offers ∧ L.asEnrollment.admitted (P.kind o) := by
    have hc := hCh.invoked_face_known P ((mixed_job_trace_sublist P k Js J hJ).subset ho)
    have hT := (P.sound c o hc.1).1
    exact ⟨hc.1,hOff _ hT, L.known_face_registered _ (hHost _ hT) (hE.symm ▸ hc.2),
      hEnabled _ hT⟩
  have hP := (passive_basin_retained_in_entire_job P k Passive L offers a
    hIso hPRoot (hReg Passive hPas)).1
  have hA := (isolated_basin_excluded_from_entire_job P k Active L offers a
    hIso hARoot (hReg Active hAct)).1
  intro kind hp ha
  obtain ⟨u,hu,hU⟩ := List.mem_map.mp hp
  obtain ⟨v,hv,hV⟩ := List.mem_map.mp ha
  obtain ⟨c,hc⟩ := mem_reads_iff.mp hu
  obtain ⟨d,hd⟩ := mem_reads_iff.mp hv
  have hc' := (mixed_job_trace_sublist P k Js Passive hPas).subset hc
  have hd' := (mixed_job_trace_sublist P k Js Active hAct).subset hd
  have hC := hCh.read_focus_known_at_end P hc'
  have hD := hCh.read_focus_known_at_end P hd'
  obtain ⟨e,he,heF⟩ := (P.sound c u hC.1).2.2
  obtain ⟨f,hf,hfF⟩ := (P.sound d v hD.1).2.2
  have hfNode : f ∈ L.asResourceForest.nodes :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (P.focusInHost d f hf),
      hE.symm ▸ (hD.2 f hf).1,hE.symm ▸ (hD.2 f hf).2⟩
  obtain ⟨b,hFB⟩ := registryAncestor_exists L hfNode
  have hab : a ≠ b := by
    intro hab
    exact hA d v hd f hf (hab.symm ▸ hFB)
  exact (passive_active_no_shared_eager_type P offers hCh hHost hCanon seed hSeed hEnabled hOff
    hc' hd' hab he hf (mem_faceEdges.mpr heF) (mem_faceEdges.mpr hfF)
    hIso (hP c u hc e he) hFB) (hU.trans hV.symm)

end
end JSP960.TrueFourCycle


module

public import TrueFourCycleNativePreplantedAttachment
@[expose] public section

/-! On one clean physical prefix, two off-core scans rooted in
disjoint preplanted resource sets cannot read the same raw type.
Outside attachment is propagated along actually captured calls;
no support is demanded for uninvoked child branches. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 1600000 in
theorem disjoint_preplanted_attachments_no_shared_raw_type
    (P : Presentation O C g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {full : List (Action C O)} {roots : Set C}
    (h : Chronology P seen full) (hc : Causal P.next (roots,∅) full)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(P.data c).focus⊆seed)
    (offers core : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (hNamed : ∀ T∈os,faceEdges T⊆seed ↔ T∈core)
    (hClean : extraSnapshot P seed seen full=∅)
    (left right : Finset Edge) (hL : left⊆seed) (hR : right⊆seed) (hDisj : Disjoint left right)
    (xs ys : List (Action C O)) (hxs : xs⊆full) (hys : ys⊆full)
    (a b : C) (ha : (P.data a).focus⊆left) (hb : (P.data b).focus⊆right)
    (hCx : Causal P.next ({a},∅) xs) (hCy : Causal P.next ({b},∅) ys)
    (hNo₁ : ∀ c o,Action.invoke c o∈xs → P.kind o∉core)
    (hNo₂ : ∀ c o,Action.invoke c o∈ys → P.kind o∉core) :
    ∀ c o,Action.read c o∈xs → P.kind o∉core →
    ∀ d p,Action.read d p∈ys → P.kind o≠P.kind p := by
  classical
  let hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
  let L := h.birthLog P hHost hCanon hSeed
  let F := birthLogBoundaryForest L (L.repairMarks offers)
  obtain ⟨hF,hOutside,_⟩ := clean_preplanted_entered_branches_have_one_actual_attachment
    P hHost h hc hCanon hAll hRoots offers hOffer hClean
  change F.core=seed at hF
  have hs (S : Finset Edge) (hS : S⊆seed) (r : C) (hr : (P.data r).focus⊆S)
      (As : List (Action C O)) (hAs : As⊆full) (hCa : Causal P.next ({r},∅) As)
      (hNon : ∀ e o,Action.invoke e o∈As → P.kind o∉core) :
      ∀ c o,Action.read c o∈As → ∀ e∈(P.data c).focus,F.nearestCore e∈S := by
    let G (c : C) := ∀ e∈(P.data c).focus,F.nearestCore e∈S
    apply (hCa.good_callers (G:=G) _ _).1
    · refine ⟨?_,by simp⟩
      intro c hc e he
      obtain rfl := hc
      have heS := hr he
      have heK : e∈F.core := hF.symm ▸ hS heS
      simpa only [F.nearestCore_identity heK] using heS
    · intro c o ho hC
      have hI : Action.invoke c o∈full := hAs ho
      have hCat := (h.invoked_face_known P hI).1
      have hTy := (P.sound c o hCat).1
      obtain ⟨r,hr,hrT⟩ := (P.sound c o hCat).2.2
      have hn : ¬faceEdges (P.kind o)⊆seed := fun h=>hNon c o ho ((hNamed _ hTy).mp h)
      obtain ⟨u,_,hu,hU⟩ := hOutside c o hI hn
      have hRU : F.nearestCore r=u := hu r (mem_faceEdges.mpr hrT)
      have huS := hRU ▸ hC r hr
      intro e he
      have hE : F.nearestCore e=u := (hU e he).2
      exact hE.symm ▸ huS
  intro c o ho hn d p hp hSame
  have hc₀ := (h.read_focus_known_at_end P (hxs ho)).1
  have hd₀ := (h.read_focus_known_at_end P (hys hp)).1
  obtain ⟨e,he,hef⟩ := (P.sound c o hc₀).2.2
  obtain ⟨f,hf,hff⟩ := (P.sound d p hd₀).2.2
  have heL := hs left hL a ha xs hxs hCx hNo₁ c o ho e he
  have hfR := hs right hR b hb ys hys hCy hNo₂ d p hp f hf
  have hn' : e≠f := fun heq=>(Finset.disjoint_left.mp hDisj) heL (heq.symm ▸ hfR)
  have hx := preplanted_private_distinct_reads_force_extra P hHost h hc hCanon hAll hRoots
    offers core hOffer (fun T hT hF=>(hNamed T hT).mp hF) (hxs ho) (hys hp) he hf
    (mem_faceEdges.mpr hef) (mem_faceEdges.mpr hff) hn' hSame (hSame ▸ hn)
  rw [hClean] at hx
  simp at hx

end
end JSP960.TrueFourCycle


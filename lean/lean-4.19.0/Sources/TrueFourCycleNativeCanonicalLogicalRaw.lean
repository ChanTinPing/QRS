module

public import TrueFourCycleNativeCanonicalPortWord
@[expose] public section

/-! At a clean physical cut a repeated off-core raw read has exactly
the same private logical address, not merely the same shape depth.
Both eager reads must use the same pivot edge, and the pivot has one
canonical birth word. This is valid when replicas select different
clocks for that raw type. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem logicalPrivateReroot_eq_of_same_word
    (ban : Finset Offer) (e : HostEdge g) (c d : Call Root g os B)
    (hWord : ordinaryPrivateTail ban c.history.back=ordinaryPrivateTail ban d.history.back)
    (hF : ordinaryPrivateTail ban c.history.back≠[] → c.focus=d.focus) :
    logicalPrivateReroot ban e c=logicalPrivateReroot ban e d := by
  classical
  dsimp only [logicalPrivateReroot]
  by_cases h : ordinaryPrivateTail ban c.history.back=[]
  · simp [h,hWord.symm]
  · simp [h,hWord.symm,hF h]

set_option maxHeartbeats 3200000 in
theorem actual_clean_raw_identity_gives_one_logical_address
    (hinit : ∀ T∈os,Eligible g T)
    {seed : Finset Edge} {seen : Finset ℕ}
    {xs l r : List (Action (Call Root g os B) (Address Root g os B))}
    {roots : Set (Call Root g os B)}
    (h : Chronology (actualPresentation Root g os B hinit) seen xs)
    (hc : Causal nextCall (roots,∅) xs) (hl : l⊆xs) (hr : r⊆xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen xs=∅)
    (r₁ r₂ : Call Root g os B) (h₁ : (physicalCall r₁).focus⊆seed) (h₂ : (physicalCall r₂).focus⊆seed)
    (hw₁ : r₁.history.back=[]) (hw₂ : r₂.history.back=[])
    (hLocal₁ : Causal nextCall ({r₁},∅) l) (hLocal₂ : Causal nextCall ({r₂},∅) r)
    (hDepth₁ : ∀ c o,Action.invoke c o∈l → c.history.back.length<B)
    (hDepth₂ : ∀ c o,Action.invoke c o∈r → c.history.back.length<B)
    {c d : Call Root g os B} {o p : Address Root g os B}
    (ho : Action.read c o∈l) (hp : Action.read d p∈r)
    (bo : o.2.val∉ban) (bp : p.2.val∉ban) (hSame : o.2.val=p.2.val) :
    ∀ e : HostEdge g,logicalPrivateAddress ban e o bo=logicalPrivateAddress ban e p bp := by
  classical
  let P := actualPresentation Root g os B hinit
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  have hs : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.rfl
  let L := h.birthLog P hHost hCanon hs
  have hC := (h.read_focus_known_at_end P (hl ho)).1
  have hD := (h.read_focus_known_at_end P (hr hp)).1
  obtain ⟨a,ha,haT⟩ := (P.sound c o hC).2.2
  obtain ⟨b,hb,hbT⟩ := (P.sound d p hD).2.2
  have hab : a=b := by
    by_contra hn
    have hE := preplanted_private_distinct_reads_force_extra P hHost h hc hCanon hAll hRoots
      os.toFinset ban (fun _=>List.mem_toFinset.mpr) (fun T hT=>(hBan T hT).mpr) (hl ho) (hr hp)
      ha hb (mem_faceEdges.mpr haT) (mem_faceEdges.mpr hbT) hn hSame bp
    rw [hClean] at hE
    simp at hE
  obtain ⟨hcw,hcf⟩ := actual_clean_caller_has_canonical_word hinit h hc hl hCanon hAll hRoots
    ban hBan hClean r₁ h₁ hw₁ hLocal₁ hDepth₁ c o ho
  obtain ⟨hdw,hdf⟩ := actual_clean_caller_has_canonical_word hinit h hc hr hCanon hAll hRoots
    ban hBan hClean r₂ h₂ hw₂ hLocal₂ hDepth₂ d p hp
  have hWord := (hcw _ ha).unique (hdw _ hb) hab
  have hEq (hX : ordinaryPrivateTail ban c.history.back≠[]) : c.focus=d.focus := by
    obtain ⟨i,hi⟩ := hcf hX
    obtain ⟨j,hj⟩ := hdf (hWord ▸ hX)
    have ha' : a∈{L.bornEdge i false,L.bornEdge i true} := hi ▸ ha
    have hb' : b∈{L.bornEdge j false,L.bornEdge j true} := hj ▸ hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha' hb'
    have hIndex (u v : Bool) (he : L.bornEdge i u=L.bornEdge j v) : i=j :=
      congrArg Prod.fst (@BirthLog.birth_code_injective _ L (i,u) (j,v) he)
    have hIJ : i=j := by
      rcases ha' with ha'|ha' <;> rcases hb' with hb'|hb' <;>
        exact hIndex _ _ (ha'.symm.trans (hab.trans hb'))
    apply Finset.map_injective ⟨Subtype.val,Subtype.val_injective⟩
    subst j
    exact hi.trans hj.symm
  intro e
  have hOp : o.1=c := (catalog_mem.mp hC).1
  have hPp : p.1=d := (catalog_mem.mp hD).1
  unfold logicalPrivateAddress
  apply Prod.ext
  · rw [hOp,hPp]
    exact logicalPrivateReroot_eq_of_same_word ban e c d hWord hEq
  · exact Subtype.ext hSame

end
end JSP960.TrueFourCycle


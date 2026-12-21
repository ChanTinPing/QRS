module

public import TrueFourCycleNativeLateActualNamedPortfolio
public import TrueFourCycleNativePrivateInvokedPrefixes
@[expose] public section

/-! Fresh named rows spend their side banks at untouched
physical attachments. Since the old compiled tape observes
an entrance before an address in its private descendants,
even a much deeper clock at such a tag cannot already be old. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem old_singleton_private_entrance_really_reads_incident_offcore_type
    (seed : Finset Edge) (ban : Finset Offer) (e : HostEdge g)
    (xs : CatalogTape Root g os B) (T : OfferType (trimOffers os ban))
    (h : OldPrivateReadWord seed ban e xs [T]) :
    ∃ c o,Action.read c o∈xs ∧ (o : Address Root g os B).2.val=T.val ∧ e.val∈faceEdges T.val := by
  classical
  obtain ⟨c,o,hc,ho,hPort,hW⟩ := h
  rw [private_read_word_eq] at hW
  have hL := congrArg List.length hW
  simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at hL
  have hEmpty : privateCallWord ban o.1=[] := List.length_eq_zero_iff.mp (by omega)
  have hTail : ordinaryPrivateTail ban o.1.history.back=[] := by
    have hh := congrArg List.reverse hEmpty
    simpa only [privateCallWord,List.reverse_reverse,List.reverse_nil] using hh
  rw [hEmpty,List.nil_append,List.cons.injEq] at hW
  have hF : earliestLogicalFace ban o=o.2.val := by simp [earliestLogicalFace,hTail]
  have hEdge : e.val∈faceEdges o.2.val := by
    unfold logicalSeedPort at hPort
    split at hPort
    · rename_i h
      have hh := Option.some.inj hPort
      have hUse := h.choose_spec.2
      rw [hh,hF] at hUse
      exact hUse
    · cases hPort
  have hT : o.2.val=T.val := congrArg Subtype.val hW.1
  exact ⟨c,o,hc,hT,hT ▸ hEdge⟩

def singletonEntranceScope (ban : Finset Offer) (E : Finset (HostEdge g)) :
    Set (HostEdge g×List (OfferType (trimOffers os ban))) :=
  {z | z.1∈E ∧ z.2.length=1}

set_option maxHeartbeats 4600000 in
theorem true_answer_sweep_unread_every_address_at_unseen_named_paid_ports [Fintype Rep]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (q : ℕ)
    (Js : List (ScopedStage Root g os B Rep))
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[])
    (hCap : ∀ J∈Js,q+J.root.history.back.length≤B)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (x : ScopeKeys g os B ban Rep→ℝ) (E : Finset (HostEdge g)) :
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let G := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
    (∀ e∈E,∀ T∈os,e.val∈faceEdges T → ¬faceEdges T⊆seed →
      ∀ c o,Action.read c o∈(G.run x).1 → (o : Address Root g os B).2.val≠T) →
    ∀ e∈E,∀ a : Address Unit g (trimOffers os ban) B,∀ rep : Rep,
      ((Sum.inr (e,a),rep) : ScopeKeys g os B ban Rep)∉(G.queryProgram.run x).1 := by
  classical
  intro P guard G hNo e hE a rep hA
  let late := singletonEntranceScope (os:=os) ban E
  have hNon : ∀ f w,(f,w)∈late→w≠[] := by
    intro f w hh hNil
    have h : w.length=1 := hh.2
    rw [hNil,List.length_nil] at h
    omega
  have hAbsent : ∀ f w,(f,w)∈late→¬OldPrivateReadWord seed ban f (G.run x).1 w := by
    intro f w hw hW
    obtain ⟨hf,hlen⟩ := hw
    cases w with
    | nil => simp at hlen
    | cons T ts =>
      have hNil : ts=[] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hlen
        omega
      subst ts
      obtain ⟨c,o,hR,hT,hFace⟩ := old_singleton_private_entrance_really_reads_incident_offcore_type seed ban f _ T hW
      obtain ⟨hMem,hOutside⟩ := (mem_trim_iff os ban T.val).mp (List.mem_toFinset.mp T.property)
      exact hNo f hf T.val hMem hFace (fun h=>(hOutside ((hBan T.val hMem).mpr h))) c o hR hT
  have hScope := true_answer_sweep_private_cones_unread hinit seed seen ban q Js
    hRoot hWord hCap hAll x late hNon hAbsent _ hA
  have hPrefix : (addressGateWord a).take 1<+:addressGateWord a := List.take_prefix _ _
  have hEntry : (e,(addressGateWord a).take 1)∈late := by
    refine ⟨hE,?_⟩
    rw [List.length_take,min_eq_left]
    simp [addressGateWord]
  exact (Finset.mem_filter.mp hScope).2 _ hEntry hPrefix

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleThinOldWordFibre
public import TrueFourCycleThinFreshTicketBijection
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_thin_positive_old_zero_total_empty
    (N d k : ℕ) (G : Graph) (base : Offer) :
    offThinPositiveOldCell N d G base (k,0,0)=∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨hZ,hOld⟩ := (off_thin_positive_old_cell_mem N d G base (k,0,0) z).mp hz
  have hOld' := off_short_old_original_selector_fields N d (k+1) (k+1) (k+1) 0 G base ⟨z,hZ⟩ hOld
  obtain ⟨_,_,hEq,_,_⟩ := hOld'
  obtain ⟨e,he,hX⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨⟨m,n⟩,hP,hObj⟩ := Finset.mem_image.mp hX
  obtain ⟨_,hNe,hType,hl,hr,hCut⟩ := Finset.mem_filter.mp hP
  have hRoot : e=z.1 := congrArg Prod.fst hObj
  have hSort : z.1.1≤z.1.2 := hRoot ▸
    (physicalCompleteGraph_labels N (List.mem_toFinset.mp (Finset.mem_filter.mp he).1)).1.le
  let J := offNativeSelectedMarkLift N d (k+1) (k+1) (k+1) G base z hZ
  have hEnd := (off_thin_native_lift_focus_eq J hSort).mp hEq
  have hlEq : m.1=z.2.1.1 := congrArg (fun y : DegreeGateHostMarkedObject=>y.2.1.1) hObj
  have hrEq : n.1=z.2.1.2 := congrArg (fun y : DegreeGateHostMarkedObject=>y.2.1.2) hObj
  obtain ⟨D,hL,hWL,hVR⟩ := off_short_native_raw_parts_exist m.1 n.1 k
    ((hCut k).mpr (by omega))
  have hWL' : D.left=[] := by
    have H := congrArg List.length hWL
    unfold OffShortRawParts.leftWord at H
    simp only [List.length_append,List.length_singleton,hL,hl,Nat.add_zero] at H
    exact List.length_eq_zero_iff.mp (by omega)
  have hVR' : D.right=[] := by
    have H := congrArg List.length hVR
    unfold OffShortRawParts.rightWord at H
    simp only [List.length_append,List.length_singleton,hL,hr,Nat.add_zero] at H
    exact List.length_eq_zero_iff.mp (by omega)
  have hF : D.leftStart=D.rightStart := by
    rw [←hlEq,←hrEq,←hWL,←hVR] at hEnd
    simp only [OffShortRawParts.leftWord,OffShortRawParts.rightWord,hWL',hVR',
      List.append_nil,degree_gate_word_end_append] at hEnd
    exact hEnd
  apply hNe
  exact Prod.ext (hWL.symm.trans (by simpa [OffShortRawParts.leftWord,OffShortRawParts.rightWord,
    hWL',hVR',hF] using hVR)) hType

/-- The old-mark envelope consists of the live incident offers whose
third coordinate lies in the true enrolled set of the physical
ticket. Subsequent filters enforce the two predecessor omissions and
the actual raw nesting test. -/
def offThinTrunkRimEnrolledTips {N : ℕ} {G : Graph} {e : Edge} {k : ℕ}
    (c : OffThinActualTrunk N G e k) (x s a : ℕ) (R : List ℕ) : Finset Offer :=
  let y := ((s::R)[a]?).getD s
  let f := edge x y
  let F := offThinActualTrunkBan c∪R.dropLast.toFinset
  (offFreshIncidentOffers (liveProposals (physicalCompleteOffers N) G) f.1 f.2).filter
    (fun τ=>degreeGateThird (canonicalEdge f.1 f.2) τ∈F)

abbrev OffThinPositiveOldEnvelopes (N : ℕ) (G : Graph) (e : Edge) (k a b : ℕ)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) :=
  Σ c : OffThinActualTrunk N G e k, Σ p : ↥(offThinTrunkPorts N G e k c),
    Σ R : ↥(offThinTrunkPortRims N G e k (a+b) hSort c p),
      ↥(offThinTrunkRimEnrolledTips c p.val.1 p.val.2.1 a R.val)

/-- Membership is tested on the same physical tape and actual words.
In particular very short tapes with inseparable first occurrences
do not pass the shared-index and distinct-word tests. -/
def OffThinPositiveOldTicketRepresents
    {N : ℕ} {G : Graph} {e : Edge} {k a b : ℕ} {hSort : ∀ f∈G.toFinset,f.1<f.2}
    (q : OffThinPositiveOldEnvelopes N G e k a b hSort) (z : DegreeGateHostMarkedObject) : Prop :=
  let c := q.1.val
  let x := q.2.1.val.1
  let s := q.2.1.val.2.1
  let t := q.2.1.val.2.2
  let R := q.2.2.1.val
  let τ := q.2.2.2.val
  let PL := c.1++[(c.2,edge x s)]
  let PR := c.1++[(c.2,edge x t)]
  let T := liveProposals (physicalCompleteOffers N) G
  ∃ (L V : List ℕ) (y : ℕ) (W W' : DegreeGateWord),
    L.length=a ∧ V.length=b ∧
    (s::L).getLast?=some y ∧ (t::V).getLast?=some y ∧
    (s::R)=(s::L).dropLast++(t::V).reverse ∧
    OffShortAliasRimTrace x s L W ∧ OffShortAliasRimTrace x t V W' ∧
    let U := PL++W
    let U' := PR++W'
    degreeGateAllowedWord T e none U ∧ degreeGateAllowedWord T e none U' ∧ U≠U' ∧
    (∀ i,DegreeGateSharedIndex U U' i↔i<k+1) ∧
    (offNativePairFootprint e U U').card+1=2+(k+1+a)+b ∧
    τ∈offThinActualOldTipOffers T e U U' (edge x y).1 (edge x y).2 ∧
    z=(e,(U,U'),τ)

abbrev OffThinPositiveOldTickets (N : ℕ) (G : Graph) (e : Edge) (k a b : ℕ)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) :=
  {q : OffThinPositiveOldEnvelopes N G e k a b hSort //
    ∃ z,OffThinPositiveOldTicketRepresents q z}

theorem off_thin_old_physical_ticket_admit
    (N d k a b : ℕ) (G : Graph) (e : Edge) (base : Offer)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hd : k+1+a+b<d) (q : OffThinPositiveOldEnvelopes N G e k a b hSort)
    (z : DegreeGateHostMarkedObject) (hz : OffThinPositiveOldTicketRepresents q z) :
    z∈offThinPositiveOldCell N d G base (k,a,b) ∧ z.1=e := by
  rcases q with ⟨c,p,R,τ⟩
  let x := p.val.1
  let s := p.val.2.1
  let t := p.val.2.2
  let PL := c.val.1++[(c.val.2,edge x s)]
  let PR := c.val.1++[(c.val.2,edge x t)]
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨L,V,y,W,W',hL,hV,hYL,hYR,_,hTraceL,hTraceR,hAllowL,hAllowR,
    hNe,hCut,hOne,hTip,rfl⟩ := hz
  have hK := (off_thin_clean_trunk_roster_spec T c.val.1 k e {e.1,e.2} none c.val.2
    (fun _ h=>h) (by simp)).mp c.property |>.1
  have hWL : (PL++W).length=k+1+a := by
    simp only [PL,List.length_append,List.length_singleton,hK,
      ←off_short_alias_rim_trace_length x s L W hTraceL,hL]
  have hWR : (PR++W').length=k+1+b := by
    simp only [PR,List.length_append,List.length_singleton,hK,
      ←off_short_alias_rim_trace_length x t V W' hTraceR,hV]
  have hPL : degreeGateWordEnd e PL=edge x s := by
    unfold PL
    rw [degree_gate_word_end_append]
    rfl
  have hPR : degreeGateWordEnd e PR=edge x t := by
    unfold PR
    rw [degree_gate_word_end_append]
    rfl
  have hEL : degreeGateWordEnd e (PL++W)=edge x y := by
    rw [degree_gate_word_end_append,hPL,off_thin_rim_word_end x s L W hTraceL,hYL,Option.getD_some]
  have hER : degreeGateWordEnd e (PR++W')=edge x y := by
    rw [degree_gate_word_end_append,hPR,off_thin_rim_word_end x t V W' hTraceR,hYR,Option.getD_some]
  have hCanon : canonicalEdge (edge x y).1 (edge x y).2=edge x y := by
    have H : (edge x y).1≤(edge x y).2 := min_le_max
    exact Prod.ext (min_eq_left H) (max_eq_right H)
  have hR : (e,(PL++W,PR++W'),τ.val)∈offThinActualCompleteOldTipRow T e (PL++W) (PR++W')
      (edge x y).1 (edge x y).2 := Finset.mem_map.mpr ⟨τ.val,hTip,rfl⟩
  have hA := off_thin_actual_complete_old_row_admit N d (k+1+a) (k+1+b) (k+1) 0 G base e
    (PL++W) (PR++W') (edge x y).1 (edge x y).2 he hWL hWR (by omega) (by omega)
    hNe hCut hAllowL hAllowR (hEL.trans hCanon.symm) (hER.trans hCanon.symm)
    (by simpa only [show k+1+b-(k+1)=b by omega] using hOne) _ hR
  exact ⟨(off_thin_positive_old_cell_mem N d G base (k,a,b) _).mpr hA,rfl⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

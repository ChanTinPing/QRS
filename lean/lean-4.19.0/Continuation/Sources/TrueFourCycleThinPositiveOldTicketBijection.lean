module

public import TrueFourCycleThinPositiveOldTicketReadback
public import TrueFourCycleThinTicketProduct
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_thin_old_ticket_mark_unique
    {N : ℕ} {G : Graph} {e : Edge} {k a b : ℕ} {hSort : ∀ f∈G.toFinset,f.1<f.2}
    (v : OffThinPositiveOldEnvelopes N G e k a b hSort) (z z' : DegreeGateHostMarkedObject)
    (h : OffThinPositiveOldTicketRepresents v z) (h' : OffThinPositiveOldTicketRepresents v z') :
    z=z' := by
  rcases v with ⟨c,p,R,τ⟩
  obtain ⟨L,V,y,W,W',hL,_,hYL,hYR,hJoin,hTraceL,hTraceR,_,_,_,_,_,_,rfl⟩ := h
  obtain ⟨L',V',y',U,U',hL',_,hYL',hYR',hJoin',hTraceL',hTraceR',_,_,_,_,_,_,hZ⟩ := h'
  obtain ⟨hLeft,hRight⟩ := off_thin_joined_arm_split_unique _ _ _ _ _ _ _ _
    (hL.trans hL'.symm) hYL hYL' hYR hYR' (hJoin.symm.trans hJoin')
  subst L'; subst V'
  have h₁ := off_thin_words_unique_from_rim _ _ _ W U hTraceL hTraceL'
  have h₂ := off_thin_words_unique_from_rim _ _ _ W' U' hTraceR hTraceR'
  simpa only [←h₁,←h₂] using hZ.symm

private theorem off_thin_old_mark_ticket_unique
    {N : ℕ} {G : Graph} {e : Edge} {k a b : ℕ} {hSort : ∀ f∈G.toFinset,f.1<f.2}
    (hLong : 0<a+b) (v v' : OffThinPositiveOldEnvelopes N G e k a b hSort)
    (z : DegreeGateHostMarkedObject)
    (h : OffThinPositiveOldTicketRepresents v z) (h' : OffThinPositiveOldTicketRepresents v' z) :
    v=v' := by
  have hL₁ := (off_thin_clean_trunk_roster_spec _ v.1.val.1 k e {e.1,e.2} none v.1.val.2
    (fun _ h=>h) (by simp)).mp v.1.property |>.1
  have hL₂ := (off_thin_clean_trunk_roster_spec _ v'.1.val.1 k e {e.1,e.2} none v'.1.val.2
    (fun _ h=>h) (by simp)).mp v'.1.property |>.1
  rcases v with ⟨⟨⟨D,σ⟩,hTrunk⟩,⟨⟨x,s,t⟩,hPort⟩,⟨R,hR⟩,⟨τ,hτ⟩⟩
  rcases v' with ⟨⟨⟨D',σ'⟩,hTrunk'⟩,⟨⟨x',s',t'⟩,hPort'⟩,⟨R',hR'⟩,⟨τ',hτ'⟩⟩
  change D.length=k at hL₁
  change D'.length=k at hL₂
  let PL := D++[(σ,edge x s)]
  let PR := D++[(σ,edge x t)]
  let PL' := D'++[(σ',edge x' s')]
  let PR' := D'++[(σ',edge x' t')]
  obtain ⟨L,V,y,W,W',hL,hV,hYL,hYR,hJoin,hTraceL,hTraceR,_,_,_,_,_,_,hMark⟩ := h
  obtain ⟨L',V',y',U,U',hL',hV',hYL',hYR',hJoin',hTraceL',hTraceR',_,_,_,_,_,_,hMark'⟩ := h'
  have hMarks : (e,(PL++W,PR++W'),τ)=(e,(PL'++U,PR'++U'),τ') := hMark.symm.trans hMark'
  have hWordL : PL++W=PL'++U := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hMarks
  have hWordR : PR++W'=PR'++U' := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hMarks
  have hTip : τ=τ' := congrArg (fun z : DegreeGateHostMarkedObject=>z.2.2) hMarks
  have hEnd (D : DegreeGateWord) (σ : Offer) (f : Edge) :
      degreeGateWordEnd e (D++[(σ,f)])=f := by rw [degree_gate_word_end_append]; rfl
  obtain ⟨hP,hQ,hX,hS,hT,hLeft,hRight⟩ := off_thin_native_rim_key_unique e
    PL PR PL' PR' W W' U U' x x' s t s' t' L V L' V' (by simp [PL,PL',hL₁,hL₂])
    (by simp [PR,PR',hL₁,hL₂]) hWordL hWordR (hEnd _ _ _) (hEnd _ _ _)
    (hEnd _ _ _) (hEnd _ _ _) hTraceL hTraceR hTraceL' hTraceR' (by omega)
  subst x'; subst s'; subst t'; subst L'; subst V'
  have hRim : R=R' := (List.cons.inj (hJoin.trans hJoin'.symm)).2
  have ⟨hPrefix,hLast⟩ := off_thin_native_prefix_suffix_unique D D' [(σ,edge x s)]
    [(σ',edge x s)] (hL₁.trans hL₂.symm) hP
  have hSigma : σ=σ' := congrArg Prod.fst (List.cons.inj hLast).1
  subst D'; subst σ'; subst R'; subst τ'
  rfl


/-- Exact two-way physical readout for every nonzero retained
positive-old layout, including the short rectangle. The carrier
uses the actual masked rim and admits only legal old marks. -/
def off_thin_positive_old_ticket_equiv
    (N d J k a b : ℕ) (G : Graph) (base : Offer) (e : Edge)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hLong : 0<a+b) (hCut : k+1+a+b≤J) (hd : J<d) :
    OffThinPositiveOldTickets N G e k a b hSort ≃
      ↥((offThinPositiveOldCell N d G base (k,a,b)).filter (fun z=>z.1=e)) := by
  let S := (offThinPositiveOldCell N d G base (k,a,b)).filter (fun z=>z.1=e)
  have hd' : k+1+a+b<d := lt_of_le_of_lt hCut hd
  let f (v : OffThinPositiveOldTickets N G e k a b hSort) : ↥S :=
    ⟨v.property.choose,Finset.mem_filter.mpr
      (off_thin_old_physical_ticket_admit N d k a b G e base hSort he hd'
        v.val v.property.choose v.property.choose_spec)⟩
  have hf (v : OffThinPositiveOldTickets N G e k a b hSort) :
      OffThinPositiveOldTicketRepresents v.val (f v).val := v.property.choose_spec
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro v v' hEq
    exact Subtype.ext (off_thin_old_mark_ticket_unique hLong v.val v'.val (f v).val
      (hf v) (by rw [hEq]; exact hf v'))
  · intro z
    obtain ⟨hZ,hRoot⟩ := Finset.mem_filter.mp z.property
    have he' := (hSort e (List.mem_toFinset.mpr (Finset.mem_filter.mp he).2)).ne
    obtain ⟨q,hq⟩ := off_thin_native_old_reads_ticket N d J k a b G base e
      hSort he' hLong hCut z.val hZ hRoot
    let v : OffThinPositiveOldTickets N G e k a b hSort := ⟨q,z.val,hq⟩
    exact ⟨v,Subtype.ext (off_thin_old_ticket_mark_unique v.val (f v).val z.val (hf v) hq)⟩

/-- The exact fibre embeds into the enrolled-tip envelope. Each
individual live rim therefore has at most k+a+b+2 old marks. -/
theorem off_thin_positive_old_actual_cell_card_upper
    (N d J k a b : ℕ) (G : Graph) (base : Offer) (e : Edge)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (hLong : 0<a+b) (hCut : k+1+a+b≤J) (hd : J<d) :
    ((offThinPositiveOldCell N d G base (k,a,b)).filter (fun z=>z.1=e)).card≤
      ∑ c : OffThinActualTrunk N G e k,∑ p : ↥(offThinTrunkPorts N G e k c),
        (offThinTrunkPortRims N G e k (a+b) hSort c p).card*(k+a+b+2) := by
  have he' := (hSort e (List.mem_toFinset.mpr (Finset.mem_filter.mp he).2)).ne
  let E := off_thin_positive_old_ticket_equiv N d J k a b G base e hSort he hLong hCut hd
  have hEq := Fintype.card_congr E
  have hI : Fintype.card (OffThinPositiveOldTickets N G e k a b hSort)≤
      Fintype.card (OffThinPositiveOldEnvelopes N G e k a b hSort) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [←Fintype.card_coe,←hEq]
  refine hI.trans ?_
  simp only [OffThinPositiveOldEnvelopes,Fintype.card_sigma,Fintype.card_coe]
  apply Finset.sum_le_sum
  intro c _
  apply Finset.sum_le_sum
  intro p _
  have hConst :
      (∑ _R : ↥(offThinTrunkPortRims N G e k (a+b) hSort c p),(k+a+b+2))=
        (offThinTrunkPortRims N G e k (a+b) hSort c p).card*(k+a+b+2) := by
    simp [Finset.sum_const,nsmul_eq_mul]
  rw [←hConst]
  apply Finset.sum_le_sum
  intro R _
  have hB := off_thin_actual_trunk_ban_card he' c
  have hR := (off_thin_trunk_rim_labels hSort hLong c p R).1
  have hI : R.val.dropLast.toFinset.card≤a+b-1 :=
    (List.toFinset_card_le (l:=R.val.dropLast)).trans (by rw [List.length_dropLast,hR])
  have hU := Finset.card_union_le (offThinActualTrunkBan c) R.val.dropLast.toFinset
  unfold offThinTrunkRimEnrolledTips
  exact (off_native_equal_focus_old_tip_card _ _ _ _).trans (by omega)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

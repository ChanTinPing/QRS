module

public import TrueFourCycleActualForwardAssay
@[expose] public section

/-! Both unedited resource survival checks follow for the *chosen*
physical predecessor edge, not only for some edge supplied by a
separate existence proof. Thus an already named ancestry word and
its exact accepting-world assay use the same singleton pivot focus. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

theorem shared_active_mark_timed_pair_at_chosen_edge
    {O C : Type*} {g : Graph} {os : List Offer} {d : ℕ}
    (X : Presentation O C g os) (hg : g.Nodup)
    (label : Fin d→Offer) (i : Fin d) (x : RawTwoTape d) (hx : Function.Injective x)
    (P Q : List (Fin d×Bool)) (q : Fin d×Bool)
    (hSplit : twoClockOrder i x=P++q::Q)
    (hSame : leftPriorityFlag q=rightPriorityFlag i q)
    (pL pR : Offer→ℝ)
    (hOrdL : (c4PhaseOrder label (hybrid x d)).Perm os)
    (hOrdR : (c4PhaseOrder label (hybrid (pointSwap i x) d)).Perm os)
    (hSortL : (c4PhaseOrder label (hybrid x d)).Pairwise (fun a b => pL a<pL b))
    (hSortR : (c4PhaseOrder label (hybrid (pointSwap i x) d)).Pairwise (fun a b => pR a<pR b))
    (hLClock : pL (label q.1)=x q) (hRClock : pR (label q.1)=x q)
    (k : ℕ) (e : Edge) (he : e∈faceEdges (label q.1)) (c : C)
    (hFocus : (X.data c).focus=faceEdges (label q.1)\{e})
    (hOmit : (X.data c).parent=some (label q.1))
    (hExhaustL : ¬RawReach (pL ∘ X.kind) X.catalog X.next k c (x q))
    (hExhaustR : ¬RawReach (pR ∘ X.kind) X.catalog X.next k c (x q)) :
    let T := trueFlaggedMark label i q
    let G := (P.map (trueFlaggedMark label i)).foldl commonDeleteStep (g.toFinset,g.toFinset)
    acceptLeft G.1 T≠acceptRight G.2 T →
    ((acceptLeft G.1 T=true → (timed (pL ∘ X.kind) X.catalog X.next k c (x q)).2=true) ∧
     (acceptRight G.2 T=true → (timed (pR ∘ X.kind) X.catalog X.next k c (x q)).2=true)) := by
  intro T G hAct
  have hFlag : leftPriorityFlag q=true := by
    by_contra h
    have h0 := Bool.eq_false_iff.mpr h
    have h1 : rightPriorityFlag i q=false := hSame.symm.trans h0
    exact hAct (by simp [acceptLeft,acceptRight,T,trueFlaggedMark,h0,h1])
  have hFlagR : rightPriorityFlag i q=true := hSame.symm.trans hFlag
  have hG := shared_clock_prefix_graphs g hg label i P
  have hpL := actual_sorted_left_is_shared_schedule i x hx label
  have hpR := actual_sorted_right_is_shared_schedule i x hx label
  simp [hSplit,List.filter_append,hFlag] at hpL
  simp [hSplit,List.filter_append,hFlagR] at hpR
  rw [←hpL] at hOrdL hSortL
  rw [←hpR] at hOrdR hSortR
  have finish (p : Offer→ℝ) (hClk : p (label q.1)=x q)
      (ord₁ ord₂ : List Offer) (hOrd : (ord₁++label q.1::ord₂).Perm os)
      (hSort : (ord₁++label q.1::ord₂).Pairwise (fun a b => p a<p b))
      (hLive : Eligible (scan g ord₁).1 (label q.1))
      (hExhaust : ¬RawReach (p ∘ X.kind) X.catalog X.next k c (x q)) :
      (timed (p ∘ X.kind) X.catalog X.next k c (x q)).2=true := by
    have h := (actual_mark_acceptance_implies_paid_pair_assay X hg p ord₁ ord₂ (label q.1)
      hOrd hSort hLive e he k c hFocus
      (by intro U hU; rw [hOmit] at hU; rw [Option.some.inj hU])
      (by rw [hClk]; exact hExhaust)).2
    rw [hClk] at h
    have hTape := congrArg Prod.snd (scannerVisits_replays (X.catalog ∘ X.next)
      (p ∘ X.kind) k (x q) (X.catalog c))
    have hTime := congrArg Prod.snd (timed_reads (p ∘ X.kind) X.catalog X.next k c (x q))
    exact hTime.trans (hTape.symm.trans h)
  constructor
  · intro hA
    apply finish pL hLClock _ _ hOrdL hSortL _ hExhaustL
    rw [eligible_iff_edges]
    intro f hf
    have hSub : T.faces⊆G.1 := by by_contra hn; simp [acceptLeft,hn] at hA
    simpa only [G,hG,Prod.fst,List.mem_toFinset] using hSub (mem_offerEdges _ _ |>.mpr hf)
  · intro hA
    apply finish pR hRClock _ _ hOrdR hSortR _ hExhaustR
    rw [eligible_iff_edges]
    intro f hf
    have hSub : T.faces⊆G.2 := by by_contra hn; simp [acceptRight,hn] at hA
    simpa only [G,hG,Prod.snd,List.mem_toFinset] using hSub (mem_offerEdges _ _ |>.mpr hf)

end
end JSP960.TrueFourCycle

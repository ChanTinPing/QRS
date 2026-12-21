module

public import TrueFourCycleTrueSharedClockOrder
public import TrueFourCycleTrueForwardDiscrepancyPath
public import TrueFourCyclePhysicalPivot
@[expose] public section

/-! Necessary forward tests come from the actual accepting world at
the *same* raw priority. Used here with both resources live, the genuine
scanner yields a paired full-horizon bit, before any product estimate. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.ChronologicalScan
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
noncomputable section

variable {V : Type*} [LinearOrder V]

theorem strict_before_named_mark (prio : Offer → V) (P Q : List Offer) (T : Offer)
    (h : (P++T::Q).Pairwise (fun U W => prio U<prio W)) :
    ChronologicalScan.prior prio (prio T) (P++T::Q)=P := by
  have hpre (U : Offer) (hU : U∈P) : prio U < prio T :=
    (List.pairwise_append.mp h).2.2 U hU T List.mem_cons_self
  have hPost (U : Offer) (hU : U∈T::Q) : ¬ (prio U<prio T) := by
    rcases List.mem_cons.mp hU with rfl | hU
    · exact lt_irrefl _
    · exact not_lt_of_gt ((List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 U hU)
  unfold ChronologicalScan.prior
  rw [List.filter_append,List.filter_eq_self.mpr (fun U hU => decide_eq_true (hpre U hU)),
    List.filter_eq_nil_iff.mpr (fun U hU hD => hPost U hU (of_decide_eq_true hD)),List.append_nil]

theorem actual_mark_acceptance_implies_paid_pair_assay
    {O C : Type*} {g : Graph} {os : List Offer}
    (X : Presentation O C g os) (hg : g.Nodup)
    (prio : Offer → V) (P Q : List Offer) (T : Offer)
    (hOrd : (P++T::Q).Perm os)
    (hSort : (P++T::Q).Pairwise (fun U W => prio U<prio W))
    (hAct : Eligible (scan g P).1 T)
    (e : Edge) (he : e∈faceEdges T)
    (k : ℕ) (c : C) (hFocus : (X.data c).focus=faceEdges T\{e})
    (hParent : ∀ U,(X.data c).parent=some U → prio U=prio T)
    (hExhaust : ¬ RawReach (prio ∘ X.kind) X.catalog X.next k c (prio T)) :
    (X.data c).focus.card=2 ∧
    (scannerVisits (X.catalog ∘ X.next) (prio ∘ X.kind) k (prio T) (X.catalog c)).2=true := by
  constructor
  · rw [hFocus,Finset.card_sdiff (Finset.singleton_subset_iff.mpr he),faceEdges_card,Finset.card_singleton]
  · apply (scannerVisits_eq_physical_focus X hg prio _ hOrd hSort k c _ hExhaust hParent).mpr
    intro f hf
    unfold ChronologicalScan.untouched
    rw [strict_before_named_mark prio P Q T hSort]
    rw [hFocus] at hf
    exact eligible_iff_edges.mp hAct f (mem_faceEdges.mp (Finset.mem_sdiff.mp hf).1)

theorem shared_clock_prefix_graphs {d : ℕ} (g : Graph) (hg : g.Nodup)
    (label : Fin d → Offer) (i : Fin d) (P : List (Fin d × Bool)) :
    ((P.map (trueFlaggedMark label i)).foldl commonDeleteStep (g.toFinset,g.toFinset)) =
      ((scan g ((P.filter leftPriorityFlag).map (fun q => label q.1))).1.toFinset,
       (scan g ((P.filter (rightPriorityFlag i)).map (fun q => label q.1))).1.toFinset) := by
  have hp (A : Finset Edge × Finset Edge) :
      (P.map (trueFlaggedMark label i)).foldl commonDeleteStep A =
      (P.foldl (fun G q => flaggedSingleDelete G (label q.1) (leftPriorityFlag q)) A.1,
       P.foldl (fun G q => flaggedSingleDelete G (label q.1) (rightPriorityFlag i q)) A.2) := by
    induction P generalizing A with
    | nil => cases A; rfl
    | cons q P ih =>
      rw [List.map_cons,List.foldl_cons,ih]
      rfl
  rw [hp]
  simp only [Prod.fst,Prod.snd]
  rw [finite_flagged_scan_projection (fun (q : Fin d × Bool) => label q.1) leftPriorityFlag P g hg,
      finite_flagged_scan_projection (fun (q : Fin d × Bool) => label q.1) (rightPriorityFlag i) P g hg]

theorem shared_active_nonpivot_has_actual_paired_assay
    {O C : Type*} {g : Graph} {os : List Offer} {d : ℕ}
    (X : Presentation O C g os) (hg : g.Nodup)
    (label : Fin d → Offer) (i : Fin d) (x : RawTwoTape d) (hx : Function.Injective x)
    (P Q : List (Fin d × Bool)) (q : Fin d × Bool)
    (hSplit : twoClockOrder i x = P++q::Q)
    (hSame : leftPriorityFlag q = rightPriorityFlag i q)
    (pL pR : Offer → ℝ)
    (hOrdL : (c4PhaseOrder label (hybrid x d)).Perm os)
    (hOrdR : (c4PhaseOrder label (hybrid (pointSwap i x) d)).Perm os)
    (hSortL : (c4PhaseOrder label (hybrid x d)).Pairwise (fun a b => pL a < pL b))
    (hSortR : (c4PhaseOrder label (hybrid (pointSwap i x) d)).Pairwise (fun a b => pR a < pR b))
    (hLClock : pL (label q.1)=x q) (hRClock : pR (label q.1)=x q)
    (k : ℕ) (call : Edge → C)
    (hFocus : ∀ e ∈ faceEdges (label q.1), (X.data (call e)).focus=faceEdges (label q.1)\{e})
    (hParent : ∀ e,(X.data (call e)).parent=none)
    (hExhaust : ∀ e, ¬RawReach (pL ∘ X.kind) X.catalog X.next k (call e) (x q) ∧
                     ¬RawReach (pR ∘ X.kind) X.catalog X.next k (call e) (x q)) :
    let T := trueFlaggedMark label i q
    let G := (P.map (trueFlaggedMark label i)).foldl commonDeleteStep (g.toFinset,g.toFinset)
    acceptLeft G.1 T ≠ acceptRight G.2 T →
    ∃ e∈T.faces, e∈actualDeleteDifference G ∧
      (X.data (call e)).focus.card=2 ∧
      ((acceptLeft G.1 T=true ∧
        (scannerVisits (X.catalog ∘ X.next) (pL ∘ X.kind) k (x q) (X.catalog (call e))).2=true) ∨
       (acceptRight G.2 T=true ∧
        (scannerVisits (X.catalog ∘ X.next) (pR ∘ X.kind) k (x q) (X.catalog (call e))).2=true)) := by
  intro T G hAct
  have hFlag : leftPriorityFlag q = true := by
    by_contra h
    have h0 := Bool.eq_false_iff.mpr h
    have h1 : rightPriorityFlag i q=false := hSame.symm.trans h0
    exact hAct (by simp [acceptLeft,acceptRight,T,trueFlaggedMark,h0,h1])
  have hFlagR : rightPriorityFlag i q=true := hSame.symm.trans hFlag
  have hG := shared_clock_prefix_graphs g hg label i P
  obtain ⟨e,he,heD⟩ := common_acceptance_diff_reads_a_different_edge G T hSame hAct
  have hpL := actual_sorted_left_is_shared_schedule i x hx label
  have hpR := actual_sorted_right_is_shared_schedule i x hx label
  simp [hSplit,List.filter_append,hFlag] at hpL
  simp [hSplit,List.filter_append,hFlagR] at hpR
  rw [←hpL] at hOrdL hSortL
  rw [←hpR] at hOrdR hSortR
  have hT : e ∈ faceEdges (label q.1) := he
  cases hLiveL : acceptLeft G.1 T
  · have hLiveR : acceptRight G.2 T=true := by
      cases hh : acceptRight G.2 T <;> simp_all
    have hLive : Eligible (scan g ((P.filter (rightPriorityFlag i)).map (fun q => label q.1))).1 (label q.1) := by
      rw [eligible_iff_edges]
      intro f hf
      have hSub : T.faces⊆G.2 := by by_contra hn; simp [acceptRight,hn] at hLiveR
      simpa only [G,hG,Prod.snd,List.mem_toFinset] using hSub (mem_offerEdges _ _ |>.mpr hf)
    have h := actual_mark_acceptance_implies_paid_pair_assay X hg pR _ _ (label q.1)
      hOrdR hSortR hLive e hT k (call e) (hFocus e hT)
      (by simp [hParent e]) (by rw [hRClock]; exact (hExhaust e).2)
    rw [hRClock] at h
    exact ⟨e,he,heD,h.1,Or.inr ⟨hLiveR,h.2⟩⟩
  · have hLive : Eligible (scan g ((P.filter leftPriorityFlag).map (fun q => label q.1))).1 (label q.1) := by
      rw [eligible_iff_edges]
      intro f hf
      have hSub : T.faces⊆G.1 := by by_contra hn; simp [acceptLeft,hn] at hLiveL
      simpa only [G,hG,Prod.fst,List.mem_toFinset] using hSub (mem_offerEdges _ _ |>.mpr hf)
    have h := actual_mark_acceptance_implies_paid_pair_assay X hg pL _ _ (label q.1)
      hOrdL hSortL hLive e hT k (call e) (hFocus e hT)
      (by simp [hParent e]) (by rw [hLClock]; exact (hExhaust e).1)
    rw [hLClock] at h
    exact ⟨e,he,heD,h.1,Or.inl ⟨rfl,h.2⟩⟩


end
end JSP960.TrueFourCycle


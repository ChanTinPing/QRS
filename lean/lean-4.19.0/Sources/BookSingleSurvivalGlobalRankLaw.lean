module

public import BookSingleSurvivalRankPermutation
@[expose] public section

/-! # Exact terminal-observable equality for a stopped cutoff and one ranking -/
namespace JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival
open Catalog PrefixMixture HistoryExpectation RankPermutation
open scoped BigOperators
set_option maxHeartbeats 900000
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance : BEq Edge := instBEqOfDecidableEq

theorem host_subset {steps : ℕ} (g : Graph) (w : PrefixTrace steps) :
    ∀ e ∈ host g w, e ∈ g := by
  induction steps generalizing g with
  | zero => intro e he; exact he
  | succ steps ih =>
    intro e he
    change e ∈ host (advance g w.1) w.2 at he
    have hh := ih (advance g w.1) w.2 e he
    cases ha : w.1 with
    | none => simpa [advance,ha] using hh
    | some a => exact mem_of_mem_remove (by simpa [advance,ha] using hh)

theorem host_length {steps : ℕ} (g : Graph) (w : PrefixTrace steps) :
    (host g w).length ≤ g.length := by
  induction steps generalizing g with
  | zero => exact le_rfl
  | succ steps ih =>
    change (host (advance g w.1) w.2).length ≤ g.length
    refine (ih _ _).trans ?_
    cases ha : w.1 with
    | none => simp [advance]
    | some a =>
      rw [advance]
      unfold removeOffer
      exact List.length_erase_le.trans (List.length_erase_le.trans List.length_erase_le)

theorem host_nodup {steps : ℕ} (g : Graph) (h : g.Nodup) (w : PrefixTrace steps) :
    (host g w).Nodup := by
  induction steps generalizing g with
  | zero => exact h
  | succ steps ih =>
    change (host (advance g w.1) w.2).Nodup
    apply ih
    cases ha : w.1 with
    | none => simpa [advance,ha] using h
    | some a => simpa [advance,ha] using remove_nodup h a

theorem live_restrict_to_host (T : Finset Offer) (g G : Graph)
    (hSub : ∀ e ∈ g, e ∈ G) :
    liveProposals (liveProposals T G) g = liveProposals T g := by
  ext t
  simp only [liveProposals,Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · intro h
    exact ⟨⟨h.1,eligible_iff_edges.mpr (fun e he => hSub e (eligible_iff_edges.mp h.2 e he))⟩,h.2⟩

theorem greedy_restrict_to_host (T : Finset Offer) (q : Graph → ℝ) (fuel : ℕ)
    (g G : Graph) (hSub : ∀ e ∈ g, e ∈ G) :
    greedyMean (liveProposals T G) q fuel g = greedyMean T q fuel g := by
  induction fuel generalizing g with
  | zero => rfl
  | succ k ih =>
    simp only [greedyMean,live_restrict_to_host T g G hSub]
    split
    · apply congrArg (fun z : ℝ => z / _)
      exact Finset.sum_congr rfl (fun t _ => ih (removeOffer g t)
        (fun e he => hSub e (mem_of_mem_remove he)))
    · rfl

theorem greedy_dead (T : Finset Offer) (q : Graph → ℝ) (g : Graph)
    (h : ¬(liveProposals T g).Nonempty) (k : ℕ) : greedyMean T q k g = q g := by
  cases k
  · rfl
  · simp [greedyMean,h]

theorem prefix_then_greedy (T : Finset Offer) (q : Graph → ℝ) (fuel steps : ℕ) (g : Graph) :
    mean (prefixLaw T steps g) (fun w => greedyMean T q fuel (host g w)) =
      greedyMean T q (fuel+steps) g := by
  induction steps generalizing g with
  | zero =>
    simp [mean,prefixLaw,host]
    have hc : ({(show PrefixTrace 0 from ())} : Finset (PrefixTrace 0)).card = 1 :=
      Finset.card_singleton _
    exact (congrArg (fun n : ℕ => (n:ℝ) * greedyMean T q fuel g) hc).trans
      (by rw [Nat.cast_one, one_mul])
  | succ k ih =>
    let f (t : Option Offer) (w : PrefixTrace k) := greedyMean T q fuel (host (advance g t) w)
    change mean (compoundLaw (liveChoice T g) (fun a => prefixLaw T k (advance g a)))
      (fun x => f x.1 x.2) = _
    rw [compound_mean _ _ f,liveChoice_mean,show fuel+(k+1)=fuel+k+1 by omega,greedyMean]
    by_cases h : (liveProposals T g).Nonempty
    · simp only [ite_eq_left h]
      apply congrArg (fun z : ℝ => z / _)
      exact Finset.sum_congr rfl (fun t _ => ih _)
    · simp only [ite_eq_right h,f,advance]
      rw [ih,greedy_dead T q g h]

theorem suffixCatalog_nodup (T : Finset Offer) (g : Graph) :
    (suffixCatalog T g).Nodup := Finset.nodup_toList _

theorem suffix_catalog_set (T : Finset Offer) (g : Graph) :
    (suffixCatalog T g).toFinset = liveProposals T g := by
  ext t; simp [suffixCatalog]

theorem suffix_mean_eq_greedy (T : Finset Offer) (g : Graph) (hg : g.Nodup)
    (q : Graph → ℝ) (n : ℕ) (hn : g.length ≤ n) :
    mean (suffixLaw T g) (fun r => q (suffixTerminal T g r)) = greedyMean T q n g := by
  unfold suffixLaw suffixTerminal
  rw [rankOutcome_mean_eq_greedy _ (suffixCatalog_nodup T g) g hg q n hn,
    suffix_catalog_set,greedy_restrict_to_host T q n g g (fun _ h => h)]

/-- Exact equality for every real terminal observable, between the
mixed actual accepted-prefix/fresh-suffix law and a single global
uniform rank of the entire original proposal roster. -/
theorem mixed_terminal_mean_eq_one_rank (T : Finset Offer) (steps : ℕ)
    (g : Graph) (hg : g.Nodup) (q : Graph → ℝ)
    {m : ℕ} (e : Fin m ≃ OfferType T.toList) :
    mean (mixedLaw T steps g) (fun x => q (suffixTerminal T (host g x.1) x.2)) =
      mean (rankOutcomeLaw e) (fun r => q (terminalGraph g Subtype.val r)) := by
  rw [mixedLaw,compound_mean (prefixLaw T steps g)
    (fun w => suffixLaw T (host g w)) (fun w r => q (suffixTerminal T (host g w) r))]
  calc
    _ = mean (prefixLaw T steps g) (fun w => greedyMean T q g.length (host g w)) := by
      unfold mean
      apply Finset.sum_congr rfl
      intro w _
      exact congrArg (fun z : ℝ => (prefixLaw T steps g).weight w * z)
        (suffix_mean_eq_greedy T _ (host_nodup g hg w) q _ (host_length g w))
    _ = greedyMean T q (g.length+steps) g := prefix_then_greedy T q _ _ _
    _ = _ := by
      rw [rankOutcome_mean_eq_greedy e (Finset.nodup_toList _) g hg q (g.length+steps) (by omega)]
      have hT : T.toList.toFinset = T := by ext z; simp
      rw [hT]

/-- In particular, any event depending only on the final graph
(including maximum-codegree exceedance) has literally the same probability. -/
theorem mixed_terminal_probability_eq_one_rank (T : Finset Offer) (steps : ℕ)
    (g : Graph) (hg : g.Nodup) (q : Graph → Bool)
    {m : ℕ} (e : Fin m ≃ OfferType T.toList) :
    prob (mixedLaw T steps g) (fun x => q (suffixTerminal T (host g x.1) x.2)) =
      prob (rankOutcomeLaw e) (fun r => q (terminalGraph g Subtype.val r)) :=
  mixed_terminal_mean_eq_one_rank T steps g hg (fun H => bit (q H)) e

end
end JSP960.BookSingleSurvival.GlobalRankLaw


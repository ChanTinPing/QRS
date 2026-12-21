module

public import BookSingleSurvivalPrefixMixture
public import RemovalPriorityLaw
@[expose] public section

/-! # Accepted-history expectations under a single uniform priority ranking -/
namespace JSP960.BookSingleSurvival.HistoryExpectation
open JSP960.RemovalPriorityLaw JSP960.RemovalTerminalLaw
open JSP960.TerminalInvariants JSP960.RemovalProcess
open PrefixMixture
open scoped BigOperators
set_option maxHeartbeats 900000
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance : BEq Edge := instBEqOfDecidableEq
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def fiberMean (book : List Offer) (g : Graph) (hist : List Offer)
    (q : Graph → ℝ) : ℝ :=
  (∑ order ∈ historyFiber book g hist, q (scan g order).1)/(historyFiber book g hist).card

theorem local_mem_history {book order hist : List Offer} {g : Graph} :
    order ∈ historyFiber book g hist ↔ order.Perm book ∧ (scan g order).2.take hist.length = hist := by
  classical
  simp [historyFiber,List.mem_permutations]

theorem local_live_iff {book : List Offer} {g : Graph} {t : Offer} :
    t ∈ liveOffers book g ↔ t ∈ book ∧ Eligible g t := by
  classical
  simp [liveOffers]

theorem graph_replay_append (g : Graph) (a b : List Offer) :
    replay g (a++b) = replay (replay g a) b := by
  induction a generalizing g with
  | nil => rfl
  | cons x a ih => exact ih (removeOffer g x)

theorem replay_has_nodup (g : Graph) (hg : g.Nodup) (hist : List Offer) :
    (replay g hist).Nodup := by
  induction hist generalizing g with
  | nil => exact hg
  | cons x xs ih => exact ih _ (remove_nodup hg x)

/-- With a nonempty next-live roster, the father fiber is the
disjoint union of one-step child fibers; all rejected offers stay
unobserved. -/
theorem history_partition (book : List Offer) (g : Graph) (hg : g.Nodup) (hist : List Offer)
    (hLive : (liveOffers book (replay g hist)).Nonempty) :
    ((liveOffers book (replay g hist)).biUnion (fun t => historyFiber book g (hist++[t]))) =
      historyFiber book g hist := by
  classical
  obtain ⟨u,hu⟩ := hLive
  obtain ⟨hub,hul⟩ := local_live_iff.mp hu
  ext order
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨hp,hp'⟩ := local_mem_history.mp h
    refine local_mem_history.mpr ⟨hp,?_⟩
    have hh := congrArg (List.take hist.length) hp'
    simpa [List.take_take,List.take_append_of_le_length] using hh
  · intro h
    obtain ⟨hp,hp'⟩ := local_mem_history.mp h
    obtain ⟨t,ht⟩ := nextAfter_exists_of_live hg hp' (hp.mem_iff.mpr hub) hul
    have hT := nextAfter_support ht
    refine ⟨t,local_live_iff.mpr ⟨hp.mem_iff.mp hT.1,hT.2⟩,local_mem_history.mpr ⟨hp,?_⟩⟩
    simpa using (nextAfter_scan g hist t order).mp ht

theorem child_history_disjoint (book : List Offer) (g : Graph) (hist : List Offer) :
    (↑(liveOffers book (replay g hist)) : Set Offer).PairwiseDisjoint
      (fun u => historyFiber book g (hist++[u])) := by
  intro x _ y _ hxy
  refine Finset.disjoint_left.mpr fun order hx hy => hxy ?_
  have hh := (local_mem_history.mp hx).2.symm.trans (by
    have h := (local_mem_history.mp hy).2
    simpa only [List.length_append,List.length_singleton] using h)
  exact (List.cons.inj (List.append_cancel_left hh)).1

theorem child_nonempty (book : List Offer) (hb : book.Nodup) (g : Graph) (hg : g.Nodup)
    (hist : List Offer) (hHist : (historyFiber book g hist).Nonempty)
    (t : Offer) (ht : t ∈ liveOffers book (replay g hist)) :
    (historyFiber book g (hist++[t])).Nonempty := by
  have hh := nextAfter_card_mul_eq_history book hb g hg hist ht
  rw [←historyFiber_snoc] at hh
  apply Finset.card_pos.mp
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,mul_zero] at hh
  exact (Finset.card_pos.mpr hHist).ne' hh.symm

/-- Exact tower identity at one accepted deletion in the original
single-ranking process. It is not a new stochastic assumption. -/
theorem fiberMean_step (book : List Offer) (hb : book.Nodup) (g : Graph) (hg : g.Nodup)
    (hist : List Offer) (hHist : (historyFiber book g hist).Nonempty)
    (hLive : (liveOffers book (replay g hist)).Nonempty) (q : Graph → ℝ) :
    fiberMean book g hist q =
      (∑ t ∈ liveOffers book (replay g hist), fiberMean book g (hist++[t]) q) /
        (liveOffers book (replay g hist)).card := by
  let V := liveOffers book (replay g hist)
  let B := historyFiber book g hist
  let F (t : Offer) := historyFiber book g (hist++[t])
  let N (t : Offer) := ∑ order ∈ F t, q (scan g order).1
  have hh (t : Offer) (ht : t ∈ V) : (B.card:ℝ) = (V.card:ℝ)*((F t).card:ℝ) := by
    have h := nextAfter_card_mul_eq_history book hb g hg hist ht
    rw [←historyFiber_snoc] at h
    exact_mod_cast h.symm
  have hV : (V.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hLive).ne'
  have hB : (B.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hHist).ne'
  have he : ∑ order ∈ B, q (scan g order).1 = ∑ t ∈ V, N t := by
    change (∑ order ∈ historyFiber book g hist, _) = _
    rw [←history_partition book g hg hist hLive,Finset.sum_biUnion (child_history_disjoint book g hist)]
  change (∑ order ∈ B, _)/(B.card:ℝ) = (∑ t ∈ V, N t/((F t).card:ℝ))/(V.card:ℝ)
  rw [he, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  rw [hh t ht,div_div,mul_comm]

theorem fiber_terminal_at_dead (book : List Offer) (g : Graph) (hist order : List Offer)
    (hEmpty : ¬(liveOffers book (replay g hist)).Nonempty)
    (h : order ∈ historyFiber book g hist) : (scan g order).1 = replay g hist := by
  obtain ⟨hp,hh⟩ := local_mem_history.mp h
  have hl : (scan g order).2.length ≤ hist.length := by
    by_contra! hs
    let t := (scan g order).2[hist.length]'hs
    have hTake : (scan g order).2.take (hist.length+1) = hist++[t] := by
      rw [List.take_succ_eq_append_getElem hs,hh]
    have ht := nextAfter_support ((nextAfter_scan g hist t order).mpr hTake)
    exact hEmpty ⟨t,local_live_iff.mpr ⟨hp.mem_iff.mp ht.1,ht.2⟩⟩
  rw [List.take_of_length_le hl] at hh
  rw [←hh,replay_scan]

theorem fiberMean_at_dead (book : List Offer) (g : Graph) (hist : List Offer)
    (hHist : (historyFiber book g hist).Nonempty)
    (hEmpty : ¬(liveOffers book (replay g hist)).Nonempty) (q : Graph → ℝ) :
    fiberMean book g hist q = q (replay g hist) := by
  unfold fiberMean
  have hEq : (∑ order ∈ historyFiber book g hist,q (scan g order).1) =
      ∑ _ ∈ historyFiber book g hist,q (replay g hist) := by
    exact Finset.sum_congr rfl (fun w hw => congrArg q (fiber_terminal_at_dead book g hist w hEmpty hw))
  rw [hEq,Finset.sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀]
  exact_mod_cast (Finset.card_pos.mpr hHist).ne'

/-- Direct accepted-uniform dynamics, with deterministic fuel only
to give a finite recursion. Fuel at least the number of current edges
is sufficient, because each successful triangle strictly shrinks the graph. -/
def greedyMean (T : Finset Offer) (q : Graph → ℝ) : ℕ → Graph → ℝ
  | 0,g => q g
  | n+1,g =>
    if (liveProposals T g).Nonempty then
      (∑ t ∈ liveProposals T g, greedyMean T q n (removeOffer g t))/(liveProposals T g).card
    else q g

theorem live_roster_list (book : List Offer) (g : Graph) :
    liveOffers book g = liveProposals book.toFinset g := by
  ext t
  rw [local_live_iff]
  exact (by simp [liveProposals])

theorem remove_strict_length {g : Graph} {t : Offer} (h : Eligible g t) :
    (removeOffer g t).length < g.length := by
  unfold removeOffer
  have h1 := List.length_erase_of_mem h.1
  have h2 := List.length_erase_le (a:=(t.b,t.c)) (l:=g.erase (t.a,t.b))
  have h3 := List.length_erase_le (a:=(t.a,t.c)) (l:=(g.erase (t.a,t.b)).erase (t.b,t.c))
  have h4 := List.length_pos_of_mem h.1
  omega

/-- Conditional terminal statistics of a global random priority tape
depend on the accepted history only through its current graph. -/
theorem fiberMean_eq_greedy (book : List Offer) (hb : book.Nodup)
    (g : Graph) (hg : g.Nodup) (q : Graph → ℝ)
    (n : ℕ) (hist : List Offer) (hHist : (historyFiber book g hist).Nonempty)
    (hn : (replay g hist).length ≤ n) :
    fiberMean book g hist q = greedyMean book.toFinset q n (replay g hist) := by
  induction n generalizing hist with
  | zero =>
    have he : replay g hist = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    have hEmpty : ¬(liveOffers book (replay g hist)).Nonempty := fun ⟨t,ht⟩ =>
      by have h := (local_live_iff.mp ht).2.1; simp [he] at h
    exact fiberMean_at_dead book g hist hHist hEmpty q
  | succ n ih =>
    by_cases hLive : (liveOffers book (replay g hist)).Nonempty
    · have hh : (liveProposals book.toFinset (replay g hist)).Nonempty :=
        live_roster_list book (replay g hist) ▸ hLive
      rw [fiberMean_step book hb g hg hist hHist hLive,greedyMean,ite_eq_left hh,live_roster_list]
      apply congrArg (fun z : ℝ => z / _)
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := (live_roster_list book (replay g hist)).symm ▸ ht
      have hE := (local_live_iff.mp ht').2
      have hM : (replay g (hist++[t])).length ≤ n := by
        rw [graph_replay_append]
        have hLen := remove_strict_length hE
        change (removeOffer (replay g hist) t).length ≤ n
        omega
      rw [ih _ (child_nonempty book hb g hg hist hHist t ht') hM,graph_replay_append]
      rfl
    · have hh : ¬(liveProposals book.toFinset (replay g hist)).Nonempty :=
        live_roster_list book (replay g hist) ▸ hLive
      rw [greedyMean,ite_eq_right hh]
      exact fiberMean_at_dead book g hist hHist hLive q

theorem root_history_nonempty (book : List Offer) (g : Graph) :
    (historyFiber book g []).Nonempty :=
  ⟨book,local_mem_history.mpr ⟨List.Perm.refl _,by simp⟩⟩


end
end JSP960.BookSingleSurvival.HistoryExpectation


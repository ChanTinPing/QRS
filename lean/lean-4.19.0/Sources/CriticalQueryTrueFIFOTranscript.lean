module

public import CriticalQueryTrueFIFOCursor
@[expose] public section

/-!
# Actual terminal BFS reaches the quantitative fresh-neighbor identities
The exposure set is exactly the union of processed host neighborhoods and
forced roots. This is not an independent random subset. The full finite
fixed-sample posterior is therefore applicable at each real queue state.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
variable {V : Type*} [DecidableEq V]

theorem TrueBFSRun.actual_population (G : SimpleGraph V) [DecidableRel G.Adj] (S P : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} (hs : TrueBFSRun G S T ys F)
    (hT : T.unseen=actualUnseen G P T.processed T.roots) :
    F.unseen=actualUnseen G P F.processed F.roots := by
  induction hs with
  | nil => exact hT
  | cons T U F y ys hy hys ih =>
    apply ih
    cases hy with
    | pop x old ho newborn hn hw =>
      change T.unseen\hostHits G x T.unseen=actualUnseen G P (insert x T.processed) T.roots
      rw [hT,unseen_after_full_batch]
    | restart x hx hs hd =>
      change T.unseen.erase x=actualUnseen G P T.processed (insert x T.roots)
      rw [hT,unseen_after_forced_root]

theorem TrueBFSRun.feasible_trace (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} (hs : TrueBFSRun G S T ys F) :
    feasible T.unseen (S∩T.unseen).card ys := by
  induction hs with
  | nil T =>
    simpa only [feasible] using card_le_card (show S∩T.unseen⊆T.unseen from inter_subset_right)
  | cons T U F y ys hy hys ih =>
    cases hy with
    | pop x old h newborn hn hb =>
      let B := hostHits G x T.unseen
      have hBU : B⊆T.unseen := filter_subset _ _
      have he : newborn.toFinset=S∩B := hb
      simp only [feasible]
      change B⊆T.unseen ∧ newborn.toFinset⊆B ∧ newborn.toFinset.card≤(S∩T.unseen).card ∧
        (S∩T.unseen).card≤T.unseen.card ∧
        (S∩T.unseen).card-newborn.toFinset.card≤(T.unseen\B).card ∧
        feasible (T.unseen\B) ((S∩T.unseen).card-newborn.toFinset.card) ys
      rw [he,← intersection_quota_batch S T.unseen B hBU]
      exact ⟨hBU,inter_subset_right,card_le_card (inter_subset_inter Subset.rfl hBU),
        card_le_card inter_subset_right,card_le_card inter_subset_right,ih⟩
    | restart x h hx hd =>
      have hpos : 0<(S∩T.unseen).card := card_pos.mpr ⟨x,hx⟩
      have hq := intersection_quota_restart S T.unseen x hx
      cases he : (S∩T.unseen).card with
      | zero => omega
      | succ k =>
        change x∈T.unseen ∧ k≤(T.unseen.erase x).card ∧
          feasible (T.unseen.erase x) k ys
        rw [he,Nat.add_sub_cancel] at hq
        exact ⟨(mem_inter.mp hx).2,hq ▸ card_le_card inter_subset_right,hq ▸ ih⟩

theorem actual_fifo_from_initial (G : SimpleGraph V) [DecidableRel G.Adj] (S P : Finset V)
    (hS : S⊆P) {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (initialState P) ys F) :
    liveInvariant G S F ∧ feasible P S.card ys ∧
      traceCursor P S.card ys=(F.unseen,(S∩F.unseen).card) ∧
      F.unseen=actualUnseen G P F.processed F.roots := by
  have he : S∩P=S := inter_eq_left.mpr hS
  have hf := h.feasible_trace G S
  have hc := h.cursor G S
  simp only [initialState,he] at hf hc
  exact ⟨h.invariant G S (initial_invariant G P S hS),hf,hc,
    h.actual_population G S P (by simp [initialState,actualUnseen,neighborUnion])⟩

/-- At a real terminal graph birth, genuine in-sample non-tree neighbors
already read are exactly the active older endpoints, not latent guesses. -/
theorem real_fifo_birth_marks (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hTF : NoTriangle G) (T : LiveState V) (h : liveInvariant G S T)
    (x z : V) (hz : z∈children G x T.unseen S) :
    let old := (active T.queue).tail.toFinset
    hostHits G z (T.processed ∪ (insert x old) ∪ children G x T.unseen S) =
      insert x (hostHits G z old) := by
  exact born_neighborSet G x z _ _ _ _ h.2.2.2.2.2.2.1 hTF hz

#print axioms TrueBFSRun.actual_population
#print axioms actual_fifo_from_initial
#print axioms real_fifo_birth_marks
end JSP960.CriticalQuery.FixedSample

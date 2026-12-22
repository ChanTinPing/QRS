module

public import BookPrivateCavitySameMStaticTrueDegreeAuxSignedL2
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.HistoryExpectation JSP960.BookSingleSurvival.GlobalRankLaw
open scoped BigOperators Classical
noncomputable section

theorem degree_gate_greedy_stable_one (T : Finset Offer) (q : Graph→ℝ) (k : ℕ) :
    ∀ g : Graph,g.length≤k → greedyMean T q (k+1) g=greedyMean T q k g := by
  induction k with
  | zero =>
    intro g hg
    have hg0 : g=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst g
    apply greedy_dead
    intro h
    obtain ⟨t,ht⟩ := h
    have hEl := (mem_filter.mp ht).2
    exact List.not_mem_nil (eligible_iff_edges.mp hEl (t.a,t.b) (by simp [Offer.edges]))
  | succ k ih =>
    intro g hg
    by_cases hA : (liveProposals T g).Nonempty
    · simp only [greedyMean,ite_eq_left hA]
      apply congrArg (fun x : ℝ=>x / _)
      apply sum_congr rfl
      intro t ht
      have hEl := (mem_filter.mp ht).2
      exact ih (removeOffer g t) (by have h := remove_strict_length hEl; omega)
    · simp [greedyMean,hA]

theorem degree_gate_greedy_stable (T : Finset Offer) (q : Graph→ℝ) (g : Graph)
    (k : ℕ) (hk : g.length≤k) : greedyMean T q k g=greedyMean T q g.length g := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.add_succ,degree_gate_greedy_stable_one T q _ g (by omega),ih (by omega)]

def degreeCoverValue (T : Finset Offer) (q : Graph→ℝ) (g : Graph) : ℝ :=
  greedyMean T q g.length g

/-- Single-occurrence deletion generator cancels on an actual finite
cover roster, not only on a scalar or independent-edge replacement.
Offer types can be tagged separately without altering this identity. -/
theorem degree_gate_single_cover_generator_zero (T : Finset Offer) (q : Graph→ℝ) (g : Graph) :
    (∑ t∈liveProposals T g, (degreeCoverValue T q (removeOffer g t)-degreeCoverValue T q g))=0 := by
  let A := liveProposals T g
  by_cases hA : A.Nonempty
  · have h := degree_gate_greedy_stable_one T q g.length g le_rfl
    change greedyMean T q (g.length+1) g=degreeCoverValue T q g at h
    rw [greedyMean, ite_eq_left hA] at h
    have hs (t : Offer) (ht : t∈A) :
        greedyMean T q g.length (removeOffer g t) = degreeCoverValue T q (removeOffer g t) := by
      have hel := (mem_filter.mp ht).2
      exact degree_gate_greedy_stable T q _ _ (remove_strict_length hel).le
    have hsum : (∑ t∈A,greedyMean T q g.length (removeOffer g t)) =
        ∑ t∈A,degreeCoverValue T q (removeOffer g t) := sum_congr rfl hs
    rw [hsum] at h
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    have hMP := (div_eq_iff (by exact_mod_cast hA.card_pos.ne')).mp h
    linarith only [hMP]
  · have h0 := not_nonempty_iff_eq_empty.mp hA
    change (∑ t∈A, _)=0
    simp [h0]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

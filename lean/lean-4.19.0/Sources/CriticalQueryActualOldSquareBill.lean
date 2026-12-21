module

public import CriticalQueryOldDriftQuadratic
public import CriticalQueryActualTwoMarked
@[expose] public section

/-! # Full old-overlap deterministic Hellinger bill on true paths -/
namespace JSP960.CriticalQuery.FixedSample.TrueChronology
open Finset FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

omit [Fintype V] in
theorem sum_processed_triples (hS : S⊆P) (x0 : V) :
    (∑ i∈C.popIndices,C.triCharge x0 i)=C.cubicTally K := by
  have h : ∀ i ≤ K,(∑ j∈range i, if j∈C.popIndices then C.triCharge x0 j else 0)=C.cubicTally i := by
    intro i hi
    induction i with
    | zero => simp [cubicTally,C.initial,initialState,hitsNat,hostHits]
    | succ i ih => rw [sum_range_succ,ih (by omega),C.step_cubic_tally hS x0 i (by omega)]
  have hh := h K le_rfl
  rw [←sum_filter] at hh
  have he : (range K).filter (fun j=>j∈C.popIndices)=C.popIndices := by
    ext j
    simp only [mem_filter]
    exact ⟨And.right,fun hj=>⟨(mem_filter.mp hj).1,hj⟩⟩
  rwa [he] at hh

theorem actual_quadratic_history_bill (hS : S⊆P) (x0 : V) (B Q : ℝ)
    (hB : ∀ x y,x≠y→codegreeOff G y x≤B) (hB0 : 0≤B)
    (q : ℕ→ℝ) (hq : ∀ i∈C.popIndices,0≤q i ∧ q i≤Q) :
    (∑ i∈C.popIndices,(q i*(C.oldCount x0 i:ℝ))^2) ≤
      Q^2*((K:ℝ)*B)*C.cubicTally K := by
  have hh := squared_overlap_budget C.popIndices q (fun i=>(C.oldCount x0 i:ℝ)) Q
    ((K:ℝ)*B) hq (fun i hi=>⟨by positivity,C.old_count_uniform hS x0 i hi B hB hB0⟩)
  apply hh.trans
  have hc : (∑ i∈C.popIndices,(C.oldCount x0 i:ℝ))≤C.cubicTally K := by
    rw [← C.sum_processed_triples hS x0]
    exact sum_le_sum fun i _=>C.old_count_le_charge x0 i
  exact mul_le_mul_of_nonneg_left hc (by positivity)

omit [Fintype V] in
theorem actual_roots_in_sample (hS : S⊆P) (i : ℕ) (hi : i≤K) : (C.state i).roots⊆S := by
  intro x hx
  rcases (C.root_pending i hi) x hx with hD|hA
  · exact C.retained_subset hS i hi (mem_union_left _ hD)
  · have h : x∈active (C.state i).queue := by rw [hA]; simp
    exact (C.invariant hS i hi).2.1 (List.mem_toFinset.mpr h)

omit [Fintype V] in
/-- A root correction in the old exposure count never exceeds this
vertex's whole retained sample degree. -/
theorem actual_forced_root_count_le_sample (hS : S⊆P) (i : ℕ) (hi : i≤K) (x : V) :
    (hostHits G x (C.state i).roots).card≤(hostHits G x S).card :=
  card_le_card (filter_subset_filter _ (C.actual_roots_in_sample hS i hi))

#print axioms sum_processed_triples
#print axioms actual_quadratic_history_bill
end
end JSP960.CriticalQuery.FixedSample.TrueChronology

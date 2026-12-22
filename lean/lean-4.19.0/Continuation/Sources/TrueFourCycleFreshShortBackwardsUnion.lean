module

public import TrueFourCycleFreshShortBackwardsWidth
@[expose] public section

namespace JSP960.TrueFourCycle
open scoped BigOperators Classical
noncomputable section

/-- Disjointness of invalid times is unnecessary; the first invalid birth
may be charged by an enclosing roster counting all invalid times. -/
theorem off_fresh_short_backwards_union
    {X : Type*} [DecidableEq X] {k : ℕ}
    (A : Finset X) (bad : Fin k → X → Prop)
    (B : ℕ)
    (hB : ∀ i, (A.filter (bad i)).card ≤ B) :
    (A.filter (fun x => ∃ i, bad i x)).card ≤ k*B := by
  have hEq : A.filter (fun x => ∃ i, bad i x) =
      Finset.univ.biUnion (fun i : Fin k => A.filter (bad i)) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨fun h => ⟨h.2.choose,h.1,h.2.choose_spec⟩,
      fun ⟨i,ha,hb⟩ => ⟨ha,i,hb⟩⟩
  rw [hEq]
  refine Finset.card_biUnion_le.trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using!
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hB i))

end
end JSP960.TrueFourCycle

module

public import Response.Regular.StarSetCost
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

def hardCount (a : Option C) (I : Finset (Option C)) :=
  if a = none then 0 else I.card

theorem star_slots_le (a : Option C) (w) :
    (∑ i, ((starView d a).atSlot w i).card) ≤ hardCount a ((starView d a).selected w) := by
  cases a with
  | none => simp [starView,softView,hardCount]
  | some c => simpa [hardCount] using (starView d (some c)).card_le w

theorem star_single_pin (a : Labels C) (I J : Finset (Option C))
    (few : hardCount a.1 I + hardCount a.2 J ≤ 1)
    {i j : Fin d} (ne : j ≠ i) (x)
    (hx : x ∈ selectionBlock (starView d a.1) (starView d a.2) I J) :
    pairedSlots (starView d a.1) (starView d a.2) x i = (∅,∅) ∨
      pairedSlots (starView d a.1) (starView d a.2) x j = (∅,∅) := by
  let F := pairedSlots (starView d a.1) (starView d a.2) x
  obtain ⟨r,s⟩ := (Finset.mem_filter.mp hx).2
  have m : (∑ l, pinArity (F l)) ≤ 1 := by
    simp only [F,pinArity,pairedSlots,Finset.sum_add_distrib]
    rw [← r,← s] at few
    exact (Nat.add_le_add (star_slots_le a.1 x.1) (star_slots_le a.2 x.2)).trans few
  have h : pinArity (F i) + pinArity (F j) ≤ 1 := by
    have l := Finset.sum_le_sum_of_subset (f := fun l => pinArity (F l))
      (Finset.subset_univ ({i,j} : Finset (Fin d)))
    simpa [ne.symm] using l.trans m
  have empty (l) (q : pinArity (F l) = 0) : F l = (∅,∅) := by
    unfold pinArity at q
    exact Prod.ext (Finset.card_eq_zero.mp (by omega)) (Finset.card_eq_zero.mp (by omega))
  by_cases g : pinArity (F i) = 0
  · exact .inl (empty i g)
  · exact .inr (empty j (by omega))

end Response.Regular

module

public import TrueFourCycleIndependentOffFreshWeightedSchedulesExact
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical
noncomputable section

/-- Restore natural chronological order from a reversed fork tape.
The same shared trunk function is used by either arm. -/
theorem off_fresh_fork_order_chain_antitone
    (k l : ℕ) (T L : ℕ→ℝ)
    (hT : ∀ i j,k>i→k>j→i<j→T j<T i)
    (hL : ∀ i j,l>i→l>j→i<j→L j<L i)
    (hCross : ∀ i j,k>i→l>j→L j<T i) :
    Antitone (fun i : Fin (k+l)=>if i.1<k then T i.1 else L (i.1-k)) := by
  intro i j h
  rcases eq_or_lt_of_le h with he|he
  · subst j
    exact le_rfl
  have hi : i.1<k+l := i.2
  have hj : j.1<k+l := j.2
  have hLt : i.1<j.1 := he
  dsimp only
  by_cases hkI : i.1<k
  · by_cases hkJ : j.1<k
    · rw [ite_eq_left hkI,ite_eq_left hkJ]
      exact (hT _ _ hkI hkJ hLt).le
    · rw [ite_eq_left hkI,ite_eq_right hkJ]
      exact (hCross _ _ hkI (by omega)).le
  · have hkJ : ¬j.1<k := by omega
    rw [ite_eq_right hkI,ite_eq_right hkJ]
    exact (hL _ _ (by omega) (by omega) (by omega)).le

#print axioms off_fresh_fork_order_chain_antitone
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

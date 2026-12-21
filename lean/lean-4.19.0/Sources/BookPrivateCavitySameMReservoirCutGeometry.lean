module

public import BookPrivateCavitySameMReservoirSizeExtraction
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {E V : Type*} [DecidableEq E] [DecidableEq V]

def crossingSet (L : Finset E) (u v : E→V) (S : Finset V) : Finset E :=
  L.filter (fun e => (u e∈S ∧ v e∉S) ∨ (v e∈S ∧ u e∉S))

omit [DecidableEq E] in
theorem crossingSet_subset (L : Finset E) (u v : E→V) (S : Finset V) :
    crossingSet L u v S⊆L := Finset.filter_subset _ _

theorem crossingSet_symmDiff (L : Finset E) (u v : E→V) (S T : Finset V) :
    crossingSet L u v (symmDiff S T)=symmDiff (crossingSet L u v S) (crossingSet L u v T) := by
  ext e
  simp only [crossingSet,Finset.mem_filter,Finset.mem_symmDiff]
  tauto

theorem cut_symmDiff_le_complement_sum (L A B : Finset E) (hA : A⊆L) (hB : B⊆L) :
    (symmDiff A B).card ≤ (L\A).card+(L\B).card := by
  have h : symmDiff A B⊆(L\A)∪(L\B) := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with h|h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hA h.1,h.2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hB h.1,h.2⟩)
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

variable [Fintype V]

def hammingSide (S T : Finset V) : ℕ :=
  min (symmDiff S T).card (Fintype.card V-(symmDiff S T).card)

theorem noncrossing_maxcut_distance (L : Finset E) (u v : E→V) (S S₀ : Finset V)
    (B : ℝ)
    (hMax : (crossingSet L u v S).card≤(crossingSet L u v S₀).card)
    (hCross : B*(hammingSide S S₀:ℝ)≤((crossingSet L u v (symmDiff S S₀)).card:ℝ)) :
    (((L\crossingSet L u v S₀).card:ℝ)+B*(hammingSide S S₀:ℝ))/3 ≤
      ((L\crossingSet L u v S).card:ℝ) := by
  have h1 := cut_symmDiff_le_complement_sum L _ _
    (crossingSet_subset L u v S) (crossingSet_subset L u v S₀)
  rw [←crossingSet_symmDiff] at h1
  have h1R : ((crossingSet L u v (symmDiff S S₀)).card:ℝ) ≤
      ((L\crossingSet L u v S).card:ℝ)+((L\crossingSet L u v S₀).card:ℝ) := by exact_mod_cast h1
  have h2₀ := Finset.card_sdiff_add_card_eq_card (crossingSet_subset L u v S₀)
  have h2₁ := Finset.card_sdiff_add_card_eq_card (crossingSet_subset L u v S)
  have h2 : (L\crossingSet L u v S₀).card≤(L\crossingSet L u v S).card := by omega
  have h2R : ((L\crossingSet L u v S₀).card:ℝ)≤((L\crossingSet L u v S).card:ℝ) := by
    exact_mod_cast h2
  linarith only [hCross,h1R,h2R]

end JSP960.BookPrivateCavity.SameM.Reservoir

module

public import CriticalQueryTrueResidualCommonHole
public import CriticalQueryTrueResidualForestSpectralProbability
public import CriticalQueryFixedSampleTrace
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestHoleRow (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V) (v : V) : Finset V :=
  (residualClosedHole G R S).filter (G.Adj v)

theorem forest_hole_row_insert_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (v z : V) :
    forestHoleRow G R (insert z S) v ⊆ forestHoleRow G R S v := by
  intro y hy
  obtain ⟨hH,hAdj⟩ := mem_filter.mp hy
  obtain ⟨hR,hNot,hNo⟩ := (mem_residualClosedHole_iff G R _ y).mp hH
  exact mem_filter.mpr ⟨(mem_residualClosedHole_iff G R _ y).mpr
    ⟨hR,fun hy=>hNot (mem_insert_of_mem hy),fun x hx=>hNo x (mem_insert_of_mem hx)⟩,hAdj⟩

/-- A new exterior position can destroy only its own coordinate and
common neighbors with the observed row. The bound uses a physical
codegree, with no probabilistic or mixing premise. -/
theorem forest_hole_row_insert_removed (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (v z : V) :
    forestHoleRow G R S v \ forestHoleRow G R (insert z S) v ⊆
      insert z (R.filter (fun y=>G.Adj v y ∧ G.Adj z y)) := by
  intro y hy
  obtain ⟨hOld,hNew⟩ := mem_sdiff.mp hy
  obtain ⟨hH,hAdj⟩ := mem_filter.mp hOld
  obtain ⟨hR,hNot,hNo⟩ := (mem_residualClosedHole_iff G R S y).mp hH
  by_cases h : y=z
  · exact mem_insert.mpr (Or.inl h)
  · refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hR,hAdj,?_⟩))
    by_contra hz
    apply hNew
    apply mem_filter.mpr
    refine ⟨(mem_residualClosedHole_iff G R (insert z S) y).mpr
      ⟨hR,fun hy=> (mem_insert.mp hy).elim h hNot,?_⟩,hAdj⟩
    intro x hx hh
    rcases mem_insert.mp hx with rfl|hx
    · exact hz hh.symm
    · exact hNo x hx hh

theorem forest_hole_row_insert_loss (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (v z : V) (B : ℕ)
    (hB : (R.filter (fun y=>G.Adj v y ∧ G.Adj z y)).card≤B) :
    (forestHoleRow G R S v).card-(forestHoleRow G R (insert z S) v).card≤B+1 := by
  have h := card_le_card (forest_hole_row_insert_removed G R S v z)
  rw [card_sdiff_of_subset (forest_hole_row_insert_subset G R S v z)] at h
  exact h.trans ((card_insert_le _ _).trans (Nat.add_le_add_right hB 1))

/-- Bounded difference under one exchange of two distinct exterior
labels. The common smaller set makes the two losses one-sided, so
the oscillation is at most the maximum of the two loss bounds. -/
theorem forest_hole_row_swap_lipschitz (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (v z z' : V) (B : ℕ)
    (hB : (R.filter (fun y=>G.Adj v y ∧ G.Adj z y)).card≤B)
    (hB' : (R.filter (fun y=>G.Adj v y ∧ G.Adj z' y)).card≤B) :
    |((forestHoleRow G R (insert z S) v).card:ℝ)-
      ((forestHoleRow G R (insert z' S) v).card:ℝ)|≤(B:ℝ)+1 := by
  have ha := card_le_card (forest_hole_row_insert_subset G R S v z)
  have hb := card_le_card (forest_hole_row_insert_subset G R S v z')
  have h := forest_hole_row_insert_loss G R S v z B hB
  have h' := forest_hole_row_insert_loss G R S v z' B hB'
  have h1 : (forestHoleRow G R S v).card≤(forestHoleRow G R (insert z S) v).card+(B+1) := by omega
  have h2 : (forestHoleRow G R S v).card≤(forestHoleRow G R (insert z' S) v).card+(B+1) := by omega
  have h3 : ((forestHoleRow G R (insert z' S) v).card:ℝ)≤
      ((forestHoleRow G R (insert z S) v).card:ℝ)+((B+1:ℕ):ℝ) := by exact_mod_cast hb.trans h1
  have h4 : ((forestHoleRow G R (insert z S) v).card:ℝ)≤
      ((forestHoleRow G R (insert z' S) v).card:ℝ)+((B+1:ℕ):ℝ) := by exact_mod_cast ha.trans h2
  push_cast at h3 h4
  exact abs_le.mpr ⟨by linarith only [h3],by linarith only [h4]⟩

def forestHoleExclusion (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (y : V) : Finset V :=
  U.erase y \ U.filter (G.Adj y)

theorem forest_in_hole_iff_avoid (G : SimpleGraph V) [DecidableRel G.Adj]
    (R U S : Finset V) (hSU : S⊆U) (y : V) :
    y∈residualClosedHole G R S ↔ y∈R ∧ S⊆forestHoleExclusion G U y := by
  rw [mem_residualClosedHole_iff]
  constructor
  · rintro ⟨hR,hCr,hNo⟩
    refine ⟨hR,?_⟩
    intro x hx
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h=>hCr (h ▸ hx),hSU hx⟩,
      fun h=>hNo x hx (mem_filter.mp h).2⟩
  · rintro ⟨hR,hSub⟩
    refine ⟨hR,?_,?_⟩
    · intro hy
      exact (mem_erase.mp (mem_sdiff.mp (hSub hy)).1).1 rfl
    · intro x hx h
      exact (mem_sdiff.mp (hSub hx)).2 (mem_filter.mpr ⟨hSU hx,h⟩)

/-- Exact hypergeometric expectation of the true hole row. The
conditioning roster `U` can be the forbidden-neighborhood hole at the
row vertex, giving the expectation given that the row vertex survives. -/
theorem forest_hole_row_slice_mean (G : SimpleGraph V) [DecidableRel G.Adj]
    (R U : Finset V) (v : V) (k : ℕ) :
    sliceMean U k (fun S=>((forestHoleRow G R S v).card:ℝ)) =
      (∑ y∈R.filter (G.Adj v), (((forestHoleExclusion G U y).card.choose k):ℝ)) /
        (U.card.choose k:ℝ) := by
  classical
  let C := R.filter (G.Adj v)
  let A := U.powersetCard k
  have hRow (S : Finset V) (hS : S∈A) :
      ((forestHoleRow G R S v).card:ℝ) =
        ∑ y∈C,if S⊆forestHoleExclusion G U y then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 1
    congr 1
    ext y
    rw [forestHoleRow,mem_filter,mem_filter,mem_filter,
      forest_in_hole_iff_avoid G R U S (mem_powersetCard.mp hS).1]
    tauto
  have hA (y : V) : A.filter (fun S=>S⊆forestHoleExclusion G U y) =
      (forestHoleExclusion G U y).powersetCard k := by
    have hSub : forestHoleExclusion G U y⊆U :=
      (sdiff_subset : U.erase y \ U.filter (G.Adj y)⊆U.erase y).trans (erase_subset _ _)
    ext S
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨h.1.trans hSub,h.2⟩,h.1⟩⟩
  unfold sliceMean
  rw [card_powersetCard]
  congr 1
  trans (∑ S∈A,∑ y∈C,if S⊆forestHoleExclusion G U y then (1:ℝ) else 0)
  · exact sum_congr rfl hRow
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [←sum_filter,hA,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]

end
end JSP960.CriticalQuery.FixedSample


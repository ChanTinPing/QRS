module

public import CriticalQueryTrueResidualForestActualHoleTail
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Given that v survives, a neighbor y is already unavailable as a
sample coordinate. The forbidden coordinates for survival of y have
size d(y)-1-codeg(v,y) in the residual roster. -/
theorem forest_hole_neighbor_forbidden_size (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (v y : V) (hv : v∈R) (hy : G.Adj v y) :
    let U := forestHoleExclusion G R v
    let d := (R.filter (G.Adj y)).card
    let b := (R.filter (fun z=>G.Adj v z ∧ G.Adj y z)).card
    (U.filter (G.Adj y)).card+1+b=d ∧
      (forestHoleExclusion G U y).card=U.card-(d-1-b) := by
  classical
  dsimp only
  let U := forestHoleExclusion G R v
  let B := R.filter (fun z=>G.Adj v z ∧ G.Adj y z)
  let D := R.filter (G.Adj y)
  have hyU : y∉U := fun h=>(mem_sdiff.mp h).2 (mem_filter.mpr
    ⟨(mem_erase.mp (mem_sdiff.mp h).1).2,hy⟩)
  have hvB : v∉B := fun h=>G.loopless.irrefl v (mem_filter.mp h).2.1
  have hDis : Disjoint (U.filter (G.Adj y)) (insert v B) := by
    rw [disjoint_left]
    intro z hz h
    have hU := mem_sdiff.mp (mem_filter.mp hz).1
    rcases mem_insert.mp h with rfl|h
    · exact notMem_erase _ _ hU.1
    · exact hU.2 (mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)
  have hUnion : U.filter (G.Adj y)∪insert v B=D := by
    ext z
    constructor
    · intro h
      rcases mem_union.mp h with h|h
      · exact mem_filter.mpr ⟨(mem_erase.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2,(mem_filter.mp h).2⟩
      · rcases mem_insert.mp h with rfl|h
        · exact mem_filter.mpr ⟨hv,hy.symm⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
    · intro h
      obtain ⟨hz,hA⟩ := mem_filter.mp h
      by_cases hvz : z=v
      · exact mem_union_right _ (mem_insert.mpr (Or.inl hvz))
      · by_cases hV : G.Adj v z
        · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨hz,hV,hA⟩))
        · exact mem_union_left _ (mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvz,hz⟩,fun hh=>hV (mem_filter.mp hh).2⟩,hA⟩)
  have hCount : (U.filter (G.Adj y)).card+1+B.card=D.card := by
    rw [←hUnion,card_union_of_disjoint hDis,card_insert_of_notMem hvB]
    omega
  refine ⟨hCount,?_⟩
  change (U.erase y \ U.filter (G.Adj y)).card=U.card-(D.card-1-B.card)
  rw [erase_eq_of_notMem hyU,card_sdiff_of_subset (filter_subset _ _)]
  omega

lemma forest_hole_add_many_row (G : SimpleGraph V) [DecidableRel G.Adj]
    (R P J : Finset V) (v : V) (B : ℕ)
    (hB : ∀ z∈J, (R.filter (fun y=>G.Adj v y ∧ G.Adj z y)).card≤B) :
    forestHoleRow G R (P∪J) v⊆forestHoleRow G R P v ∧
    (forestHoleRow G R P v).card≤(forestHoleRow G R (P∪J) v).card+J.card*(B+1) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert z J hz ih =>
    obtain ⟨hSub,hSize⟩ := ih (fun x hx=>hB x (mem_insert_of_mem hx))
    rw [union_insert,card_insert_of_notMem hz]
    have hn := forest_hole_row_insert_subset G R (P∪J) v z
    have hl := forest_hole_row_insert_loss G R (P∪J) v z B (hB z (mem_insert_self _ _))
    have hcard := card_le_card hn
    refine ⟨hn.trans hSub,?_⟩
    rw [Nat.add_mul,one_mul]
    omega

/-- One proof for all adaptive omitted sets J. First strip a row's
actual forbidden labels from the full sample, then at most |J| extra
surviving labels. No union bound over choices of J is needed. -/
theorem forest_adaptive_omission_row (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S J : Finset V) (hSR : S⊆R) (v : V) (B K : ℕ) (hJ : J.card≤K)
    (hv : v∈residualClosedHole G R (S\J))
    (hB : ∀ z∈R,z≠v → (R.filter (fun y=>G.Adj v y ∧ G.Adj z y)).card≤B) :
    let U := forestHoleExclusion G R v
    forestHoleRow G R (S∩U) v⊆forestHoleRow G R (S\J) v ∧
    (forestHoleRow G R (S\J) v).card≤(forestHoleRow G R (S∩U) v).card+K*(B+1) := by
  dsimp only
  let U := forestHoleExclusion G R v
  let P := S\J
  let T := S∩U
  let J' := T\P
  have hp : P⊆T := by
    have h := (forest_in_hole_iff_avoid G R R P (sdiff_subset.trans hSR) v).mp hv
    exact fun x hx=>mem_inter.mpr ⟨(mem_sdiff.mp hx).1,h.2 hx⟩
  have hUnion : P∪J'=T := by
    ext z
    simp only [J',mem_union,mem_sdiff]
    exact ⟨fun h=>h.elim (fun hz=>hp hz) And.left,fun h=>by by_cases hh : z∈P <;> tauto⟩
  have hSubJ : J'⊆J := by
    intro z hz
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hz
    by_cases h : z∈J
    · exact h
    · exact False.elim (hn (mem_sdiff.mpr ⟨(mem_inter.mp ht).1,h⟩))
  have hJ' := (card_le_card hSubJ).trans hJ
  have hC (z : V) (hz : z∈J') :
      (R.filter (fun y=>G.Adj v y ∧ G.Adj z y)).card≤B := by
    have hZU := (mem_inter.mp (mem_sdiff.mp hz).1).2
    obtain ⟨hV,hR⟩ := mem_erase.mp (mem_sdiff.mp hZU).1
    exact hB z hR hV
  obtain ⟨hMono,hSize⟩ := forest_hole_add_many_row G R P J' v B hC
  rw [hUnion] at hMono hSize
  exact ⟨hMono,hSize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hJ') _)⟩

end
end JSP960.CriticalQuery.FixedSample


module

public import Response.Zigzag.Occupancy
@[expose] public section

/-! Actual row-column intersection witnesses under a uniform slot
permutation. Two distinct active cells have disjoint vertex sets. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X]

abbrev CellWitness (I J X : Type*) := I × J × Finset X

def cellVertices (c : CellWitness I J X) : Finset X := c.2.2

def cellRow (c : CellWitness I J X) : I := c.1

def cellColumn (c : CellWitness I J X) : J := c.2.1

def cellCatalogue (V : Finset X) (row : I → Finset X) : Finset (CellWitness I J X) :=
  (univ : Finset (I × J)).biUnion fun p =>
    (((row p.1 ∩ V).powerset).filter (fun S => 2 ≤ S.card)).image (fun S => (p.1,p.2,S))

def cellIntersection (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (σ : Equiv.Perm V) (i : I) (j : J) : Finset X :=
  (row i ∩ V).filter (fun v => Slots.move σ v ∈ column j)

def activeCells (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (σ : Equiv.Perm V) : Finset (CellWitness I J X) :=
  (cellCatalogue (J:=J) V row).filter (fun c =>
    cellVertices c = cellIntersection V row column σ (cellRow c) (cellColumn c))

theorem cellCatalogue_mem (V : Finset X) (row : I → Finset X) (c : CellWitness I J X) :
    c ∈ cellCatalogue V row ↔ cellVertices c ⊆ row (cellRow c) ∩ V ∧ 2 ≤ (cellVertices c).card := by
  rcases c with ⟨i,j,S⟩
  unfold cellCatalogue
  constructor
  · intro h
    obtain ⟨⟨i',j'⟩,_,h⟩ := mem_biUnion.mp h
    obtain ⟨T,ht,e⟩ := mem_image.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨mem_powerset.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  · rintro ⟨h,hh⟩
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_image.mpr ⟨S,
      mem_filter.mpr ⟨mem_powerset.mpr h,hh⟩,rfl⟩⟩

theorem activeCells_pairwiseDisjoint (V : Finset X) (row : I → Finset X) (column : J → Finset X)
    (rdis : Pairwise fun i j => Disjoint (row i) (row j)) (cdis : Pairwise fun i j => Disjoint (column i) (column j))
    (σ : Equiv.Perm V) :
    (activeCells V row column σ : Set (CellWitness I J X)).PairwiseDisjoint cellVertices := by
  rintro ⟨i,j,S⟩ hs ⟨i',j',T⟩ ht ne
  obtain ⟨_,hS⟩ := mem_filter.mp hs
  obtain ⟨_,hT⟩ := mem_filter.mp ht
  refine disjoint_left.mpr fun v hv ht => ?_
  rw [hS] at hv
  rw [hT] at ht
  unfold cellIntersection at hv ht
  have hsrow := (mem_inter.mp (mem_filter.mp hv).1).1
  have htrow := (mem_inter.mp (mem_filter.mp ht).1).1
  have hscol := (mem_filter.mp hv).2
  have htcol := (mem_filter.mp ht).2
  have ei : i = i' := by
    by_contra neq
    exact disjoint_left.mp (rdis neq) hsrow htrow
  have ej : j = j' := by
    by_contra neq
    exact disjoint_left.mp (cdis neq) hscol htcol
  subst i'
  subst j'
  exact ne (congrArg (fun D : Finset X => (i,j,D)) (hS.trans hT.symm))

theorem activeCells_fits {V : Finset X} {row : I → Finset X} {column : J → Finset X}
    {σ : Equiv.Perm V} {A : Finset (CellWitness I J X)} (sub : A ⊆ activeCells V row column σ) :
    Slots.fits (V:=V) (fun s : A => cellVertices s.val) (fun s : A => column (cellColumn s.val)) σ := by
  intro c v hv
  change v ∈ cellVertices c.val at hv
  rw [(mem_filter.mp (sub c.property)).2] at hv
  unfold cellIntersection at hv
  exact (mem_filter.mp hv).2

def cellOccupancy (A : Finset (CellWitness I J X)) : ℕ := ∑ c ∈ A, (cellVertices c).card

omit [Fintype I] [Fintype J] in
theorem cellOccupancy_union {A : Finset (CellWitness I J X)}
    (dis : (A : Set (CellWitness I J X)).PairwiseDisjoint cellVertices) :
    (A.biUnion cellVertices).card = cellOccupancy A := card_biUnion dis

end Response.Zigzag.Replica.FibreRepair

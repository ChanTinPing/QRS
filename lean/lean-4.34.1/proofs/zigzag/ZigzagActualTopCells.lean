module

public import ZigzagWeightedTopExtraction
@[expose] public section

/-! The extracted top classes are exactly the full-size active cells
of the row-column placement. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

def topBlocks (P : Finset (Finset X)) (b : ℕ) : Finset (Finset X) :=
  P.filter fun D => D.card = b

def topRowCells (V : Finset X) (rows cols : Finset (Finset X)) (b : ℕ) (σ : Equiv.Perm V) :
    Finset (CellWitness rows cols X) :=
  (activeCells V (fun i : rows => i.val) (fun j : cols => j.val) σ).filter fun c => (cellVertices c).card = b

private theorem topCell_of_match {V : Finset X} {rows cols : Finset (Finset X)} {b : ℕ}
    (b2 : 2 ≤ b) (sub : ∀ D ∈ rows, D ⊆ V) (σ : Equiv.Perm V) {D : Finset X}
    (hD : D ∈ topMatches V (topBlocks rows b) (topBlocks cols b) σ) :
    ∃ c ∈ topRowCells V rows cols b σ, cellVertices c = D ∧ (cellRow c).val = D := by
  obtain ⟨hr,hc⟩ := mem_filter.mp hD
  obtain ⟨hr,rc⟩ := mem_filter.mp hr
  obtain ⟨hc,_⟩ := mem_filter.mp hc
  let c : CellWitness rows cols X := (⟨D,hr⟩,⟨D.image (Slots.move σ),hc⟩,D)
  have cell : cellIntersection V (fun i : rows => i.val) (fun j : cols => j.val) σ (cellRow c) (cellColumn c) = D := by
    change (D ∩ V).filter (fun v => Slots.move σ v ∈ D.image (Slots.move σ)) = D
    rw [inter_eq_left.mpr (sub D hr)]
    exact filter_eq_self.mpr (fun v hv => mem_image_of_mem _ hv)
  have memC : c ∈ cellCatalogue (J:=cols) V (fun i : rows => i.val) :=
    (cellCatalogue_mem V _ _).mpr ⟨subset_inter (fun _ h => h) (sub D hr),(show 2 ≤ D.card by omega)⟩
  exact ⟨c,mem_filter.mpr ⟨mem_filter.mpr ⟨memC,cell.symm⟩,rc⟩,rfl,rfl⟩

private theorem topCell_match {V : Finset X} {rows cols : Finset (Finset X)} {b : ℕ}
    (rCap : ∀ D ∈ rows, D.card ≤ b) (cCap : ∀ D ∈ cols, D.card ≤ b) (σ : Equiv.Perm V)
    {c : CellWitness rows cols X} (hc : c ∈ topRowCells V rows cols b σ) :
    cellVertices c = (cellRow c).val ∧
      (cellRow c).val ∈ topMatches V (topBlocks rows b) (topBlocks cols b) σ ∧
      (cellVertices c).image (Slots.move σ) = (cellColumn c).val := by
  obtain ⟨ha,size⟩ := mem_filter.mp hc
  obtain ⟨cat,_⟩ := mem_filter.mp ha
  have rs : cellVertices c ⊆ (cellRow c).val :=
    ((cellCatalogue_mem V (fun i : rows => i.val) c).mp cat).1.trans inter_subset_left
  have cs : (cellVertices c).image (Slots.move σ) ⊆ (cellColumn c).val := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact activeCells_fits (singleton_subset_iff.mpr ha) (⟨c,mem_singleton_self _⟩) x hx
  have rsz : (cellRow c).val.card = b := by
    have h := card_le_card rs
    have e := rCap _ (cellRow c).property
    omega
  have csz : (cellColumn c).val.card = b := by
    have h := card_le_card cs
    rw [card_image_of_injective _ (Slots.move σ).injective] at h
    have e := cCap _ (cellColumn c).property
    omega
  have er := eq_of_subset_of_card_le rs (by rw [rsz,size])
  have ec := eq_of_subset_of_card_le cs (by rw [card_image_of_injective _ (Slots.move σ).injective,csz,size])
  refine ⟨er,mem_filter.mpr ⟨mem_filter.mpr ⟨(cellRow c).property,rsz⟩,?_⟩,ec⟩
  rw [← er,ec]
  exact mem_filter.mpr ⟨(cellColumn c).property,csz⟩

theorem topRowCells_card {V : Finset X} (rows cols : Finset (Finset X)) {b : ℕ}
    (b2 : 2 ≤ b) (sub : ∀ D ∈ rows, D ⊆ V)
    (rCap : ∀ D ∈ rows, D.card ≤ b) (cCap : ∀ D ∈ cols, D.card ≤ b) (σ : Equiv.Perm V) :
    (topRowCells V rows cols b σ).card = (topMatches V (topBlocks rows b) (topBlocks cols b) σ).card := by
  apply card_bij (fun c _ => (cellRow c).val)
  · exact fun c hc => (topCell_match rCap cCap σ hc).2.1
  · intro c hc d hd e
    obtain ⟨hcV,_,hcC⟩ := topCell_match rCap cCap σ hc
    obtain ⟨hdV,_,hdC⟩ := topCell_match rCap cCap σ hd
    have vc := hcV.trans (e.trans hdV.symm)
    have cc : (cellColumn c).val = (cellColumn d).val := by rw [← hcC,← hdC,vc]
    exact Prod.ext (Subtype.ext e) (Prod.ext (Subtype.ext cc) vc)
  · intro a ha
    obtain ⟨c,hc,_,h⟩ := topCell_of_match b2 sub σ ha
    exact ⟨c,hc,h⟩

theorem topResidualCells_disjoint {V : Finset X} (rows cols : Finset (Finset X)) {b : ℕ}
    (b2 : 2 ≤ b) (sub : ∀ D ∈ rows, D ⊆ V)
    (rdis : (rows : Set (Finset X)).PairwiseDisjoint id)
    (cdis : (cols : Set (Finset X)).PairwiseDisjoint id)
    (σ : Equiv.Perm V) {A : Finset (Finset X)}
    (asub : A ⊆ topMatches V (topBlocks rows b) (topBlocks cols b) σ)
    {c : CellWitness rows cols X}
    (hc : c ∈ activeCells V (fun i : rows => i.val) (fun j : cols => j.val) σ)
    (sz : (cellVertices c).card < b) : Disjoint (A.biUnion id) (cellVertices c) := by
  refine disjoint_left.mpr fun v hv hcv => ?_
  obtain ⟨D,hD,hv⟩ := mem_biUnion.mp hv
  obtain ⟨z,hz,eq,_⟩ := topCell_of_match b2 sub σ (asub hD)
  have hza := (mem_filter.mp hz).1
  have zd : (cellVertices z).card = b := (mem_filter.mp hz).2
  have ne : z ≠ c := by rintro rfl; omega
  have d := activeCells_pairwiseDisjoint V (fun i : rows => i.val) (fun j : cols => j.val)
    (fun i j e => rdis i.property j.property (fun eq => e (Subtype.ext eq)))
    (fun i j e => cdis i.property j.property (fun eq => e (Subtype.ext eq))) σ hza hc ne
  exact disjoint_left.mp d (eq.symm ▸ hv) hcv

theorem cellPairCount_top_split {V : Finset X} (rows cols : Finset (Finset X)) {b : ℕ}
    (b2 : 2 ≤ b) (sub : ∀ D ∈ rows, D ⊆ V)
    (rCap : ∀ D ∈ rows, D.card ≤ b) (cCap : ∀ D ∈ cols, D.card ≤ b) (σ : Equiv.Perm V) :
    let A := activeCells V (fun i : rows => i.val) (fun j : cols => j.val) σ
    cellPairCount A = b.choose 2*(topMatches V (topBlocks rows b) (topBlocks cols b) σ).card +
      cellPairCount (A.filter (fun c => (cellVertices c).card < b)) := by
  intro A
  have size {c : CellWitness rows cols X} (h : c ∈ A) : (cellVertices c).card ≤ b := by
    have s := ((cellCatalogue_mem V (fun i : rows => i.val) c).mp (mem_filter.mp h).1).1
    exact (card_le_card (s.trans inter_subset_left)).trans (rCap _ (cellRow c).property)
  have e : A.filter (fun c => ¬ (cellVertices c).card = b) = A.filter (fun c => (cellVertices c).card < b) := by
    ext c
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,lt_of_le_of_ne (size h.1) h.2⟩,fun h => ⟨h.1,h.2.ne⟩⟩
  have s := sum_filter_add_sum_filter_not A (fun c => (cellVertices c).card = b) (fun c => (cellVertices c).card.choose 2)
  rw [e] at s
  unfold cellPairCount
  rw [← s]
  congr 1
  rw [sum_congr rfl (fun c hc => congrArg (fun n => n.choose 2) (mem_filter.mp hc).2),sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  change b.choose 2*(topRowCells V rows cols b σ).card = _
  rw [topRowCells_card rows cols b2 sub rCap cCap σ]

end Response.Zigzag.Replica.FibreRepair

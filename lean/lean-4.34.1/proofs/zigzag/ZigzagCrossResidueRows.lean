module

public import ZigzagLowSparsePlacement
public import ZigzagPlacementEdges
@[expose] public section

/-! Restrict a first placement to the common part of two residues.
Both the genuine shared-edge count and the full-class coincidences
are preserved. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

def restrictRows {x : ℕ} (V : Block x) (P : Finset (Block x)) : Finset (Block x) :=
  P.image fun D => D ∩ V

theorem restrictRows_subset {x : ℕ} (V : Block x) (P : Finset (Block x)) (D : Block x)
    (hD : D ∈ restrictRows V P) : D ⊆ V := by
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hD
  exact inter_subset_right

theorem restrictRows_card_le {x b : ℕ} (V : Block x) (P : Finset (Block x))
    (cap : ∀ D ∈ P, D.card ≤ b) (D : Block x) (hD : D ∈ restrictRows V P) : D.card ≤ b := by
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hD
  exact (card_le_card inter_subset_left).trans (cap E hE)

theorem restrictRows_disjoint {x : ℕ} (V : Block x) (P : Finset (Block x))
    (pd : (P : Set (Block x)).PairwiseDisjoint id) :
    ((restrictRows V P : Finset (Block x)) : Set (Block x)).PairwiseDisjoint id := by
  intro D hD E hE neq
  obtain ⟨D₀,hD₀,rfl⟩ := mem_image.mp hD
  obtain ⟨E₀,hE₀,rfl⟩ := mem_image.mp hE
  have h : Disjoint D₀ E₀ := pd hD₀ hE₀ (fun e => neq (congrArg (fun S => S ∩ V) e))
  exact h.mono inter_subset_left inter_subset_left

theorem restrictRows_internal {x : ℕ} (V : Block x) (P : Finset (Block x)) :
    internal (restrictRows V P) = internal P ∩ inside V := by
  ext e
  unfold internal
  simp only [mem_biUnion,mem_inter]
  constructor
  · rintro ⟨D,hD,he⟩
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hD
    rw [inside_inter,mem_inter] at he
    exact ⟨⟨E,hE,he.1⟩,he.2⟩
  · rintro ⟨⟨D,hD,he⟩,ev⟩
    exact ⟨D∩V,mem_image.mpr ⟨D,hD,rfl⟩,by rw [inside_inter,mem_inter]; exact ⟨he,ev⟩⟩

theorem restrictRows_top {x b : ℕ} (V : Block x) (P : Finset (Block x))
    (cap : ∀ D ∈ P, D.card ≤ b) :
    topBlocks (restrictRows V P) b = (topBlocks P b).filter (fun D => D ⊆ V) := by
  ext D
  constructor
  · intro hD
    obtain ⟨hD,sz⟩ := mem_filter.mp hD
    obtain ⟨E,hE,rfl⟩ := mem_image.mp hD
    have hc : E.card ≤ (E∩V).card := (cap E hE).trans_eq sz.symm
    have eq := eq_of_subset_of_card_le inter_subset_left hc
    rw [eq] at sz ⊢
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hE,sz⟩,eq ▸ inter_subset_right⟩
  · intro hD
    obtain ⟨hD,sub⟩ := mem_filter.mp hD
    obtain ⟨hD,sz⟩ := mem_filter.mp hD
    exact mem_filter.mpr ⟨mem_image.mpr ⟨D,hD,inter_eq_left.mpr sub⟩,sz⟩

theorem crossResidue_cellPairCount {x : ℕ} (V : Block x) (rows cols : Finset (Block x))
    (csub : ∀ D ∈ cols, D ⊆ V)
    (pdis : (rows : Set (Block x)).PairwiseDisjoint id)
    (qdis : (cols : Set (Block x)).PairwiseDisjoint id) (σ : Equiv.Perm V) :
    (internal rows ∩ internal (Slots.rename σ.symm cols)).card =
      cellPairCount (activeCells V (fun i : restrictRows V rows => i.val) (fun j : cols => j.val) σ) := by
  rw [← placement_common_edges V (restrictRows V rows) cols (restrictRows_subset V rows)
    (restrictRows_disjoint V rows pdis) qdis σ,restrictRows_internal]
  congr 1
  rw [inter_assoc]
  congr 1
  symm
  apply inter_eq_right.mpr
  intro e he
  obtain ⟨D,hD,h⟩ := mem_biUnion.mp he
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hD
  have hs : A.image (Slots.move σ.symm) ⊆ V := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact Slots.stable σ.symm (csub _ hA hu)
  unfold inside at h ⊢
  obtain ⟨a,b⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := mem_product.mp a
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hs h₁,hs h₂⟩,b⟩

theorem crossResidue_topMatches {x b : ℕ} (V : Block x) (rows cols : Finset (Block x))
    (csub : ∀ D ∈ cols, D ⊆ V) (cap : ∀ D ∈ rows, D.card ≤ b) (σ : Equiv.Perm V) :
    topMatches V (topBlocks (restrictRows V rows) b) (topBlocks cols b) σ =
      topMatches V (topBlocks rows b) (topBlocks cols b) σ := by
  ext D
  rw [restrictRows_top V rows cap]
  simp only [topMatches,mem_filter,and_assoc]
  refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,?_ ,h.2⟩⟩
  intro v hv
  have e := csub _ (mem_filter.mp h.2).1 (mem_image_of_mem (Slots.move σ) hv)
  have q := Slots.stable σ.symm e
  rwa [Slots.move_back σ v] at q

theorem crossResidue_lowPlacement_small_le {x b K : ℕ} (V : Block x) (rows cols : Finset (Block x))
    (hb : 3 ≤ b) (hv : b < V.card) (hK : 2*K ≤ V.card)
    (cv : ∀ D ∈ cols, D ⊆ V) (rc : ∀ D ∈ rows, D.card ≤ b) (cc : ∀ D ∈ cols, D.card ≤ b)
    (rd : (rows : Set (Block x)).PairwiseDisjoint id) (cd : (cols : Set (Block x)).PairwiseDisjoint id)
    {β : ℝ} (βn : 0 ≤ β) (Ω : Finset (Equiv.Perm V))
    (occ : ∀ σ ∈ Ω, cellOccupancy (activeCells V (fun i : restrictRows V rows => i.val) (fun j : cols => j.val) σ) ≤ K) :
    let f₁ := pairRows V (fun i : restrictRows V rows => i.val)
    let f₂ := pairColumns (fun i : cols => i.val)
    let k₁ := ((topBlocks rows b).filter (fun D => D ⊆ V)).card
    let k₂ := (topBlocks cols b).card
    (∑ σ ∈ Ω, exp (2*β*(topMatches V (topBlocks rows b) (topBlocks cols b) σ).card)*
      (2:ℝ)^(internal rows ∩ internal (Slots.rename σ.symm cols)).card)/(V.card.factorial:ℝ) ≤
      exp ((K:ℝ)^2/V.card+2*(f₁:ℝ)*f₂/(V.card:ℝ)^2+
        (∑ j ∈ Ico 3 b, scaledPlacementTerm V.card b j)+exp (2*β)*((k₁:ℝ)*k₂/expected V.card b)) := by
  intro f₁ f₂ k₁ k₂
  have e := lowPlacement_small_le_general V (restrictRows V rows) cols hb hv hK
    (restrictRows_subset V rows) cv (restrictRows_card_le V rows rc) cc (restrictRows_disjoint V rows rd) cd βn Ω occ
  unfold lowPlacementWeight at e
  simp_rw [crossResidue_topMatches V rows cols cv rc,← crossResidue_cellPairCount V rows cols cv rd cd] at e
  rw [restrictRows_top V rows rc] at e
  exact e

end Response.Zigzag.Replica.FibreRepair

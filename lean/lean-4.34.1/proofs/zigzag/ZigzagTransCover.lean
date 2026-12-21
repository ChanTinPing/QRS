module

public import ZigzagTransRepeated
public import ZigzagTransCylinder
@[expose] public section

/-! Every exposed hole is either inside one of the selected cells
or charged to a column containing two different selected cells. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {row : I → Block n}
  {Q : Finset (Block n)} {A : Finset (CellWitness I Q (Fin n))}


omit [Fintype I] [DecidableEq I] in
theorem exposure_cover (hp : Q ∈ parts V b k)
    (fit : cellFit V (fun j : Q => j.val) A σ) (H : ER.Edges n) :
    internal (rename σ.symm Q) ∩ H ∩ inside (A.biUnion cellVertices) ⊆
      (A.biUnion fun c => inside (cellVertices c) ∩ H) ∪
      (repeated cellColumn A).biUnion (fun j => inside (j.val.image (move σ.symm)) ∩ H) := by
  intro e he
  obtain ⟨ha,hs⟩ := mem_inter.mp he
  obtain ⟨a,h⟩ := mem_inter.mp ha
  obtain ⟨D,hd,hD⟩ := mem_biUnion.mp a
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hd
  let j : Q := ⟨B,hb⟩
  have hfit (c : CellWitness I Q (Fin n)) (hc : c ∈ A) (x : Fin n)
      (hx : x ∈ cellVertices c) (hx' : x ∈ B.image (move σ.symm)) : cellColumn c = j := by
    have ht : move σ x ∈ (cellColumn c).val := fit c hc x hx
    have hz : move σ x ∈ j.val :=
      (allows σ B {x}).mpr (singleton_subset_iff.mpr hx') _ (mem_singleton_self _)
    by_contra ne
    exact disjoint_left.mp (separate_columns hp ne) ht hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hs).1
  obtain ⟨g₁,g₂⟩ := mem_product.mp (mem_filter.mp hD).1
  obtain ⟨c,hc,hx⟩ := mem_biUnion.mp h₁
  obtain ⟨d,hd,hy⟩ := mem_biUnion.mp h₂
  by_cases ne : c = d
  · subst d
    exact mem_union_left _ (mem_biUnion.mpr ⟨c,hc,mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,(mem_filter.mp hs).2⟩,h⟩⟩)
  have e₁ := hfit c hc e.1 hx g₁
  have e₂ := hfit d hd e.2 hy g₂
  have r := repeated_mem (key := cellColumn) hc hd ne (e₂.trans e₁.symm)
  rw [e₁] at r
  exact mem_union_right _ (mem_biUnion.mpr ⟨j,r,mem_inter.mpr ⟨hD,h⟩⟩)

omit [Fintype I] [DecidableEq I] in
theorem exposure_cells (hp : Q ∈ parts V b k)
    (fit : cellFit V (fun j : Q => j.val) A σ)
    (ha : admissible H (rename σ.symm Q) m) :
    exposed (rename σ.symm Q) (A.biUnion cellVertices) H ≤
      (∑ c ∈ A, (inside (cellVertices c) ∩ H).card) + repetitions cellColumn A := by
  refine (card_le_card (exposure_cover hp fit H)).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le (card_biUnion_le.trans ?_)))
  refine le_trans ?_ (repeated_le _ A)
  have e : (repeated cellColumn A).card = ∑ _ ∈ repeated cellColumn A, (1:ℕ) := by simp
  rw [e]
  exact sum_le_sum fun j _ => ha.2 _ (mem_image_of_mem _ j.property)
#print axioms exposure_cells

end Response.Zigzag.Replica.FibreRepair.Transition
end

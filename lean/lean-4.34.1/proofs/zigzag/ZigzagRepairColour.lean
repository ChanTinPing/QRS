module

public import ZigzagSequentialRepair
public import Response.Zigzag.Splice
@[expose] public section

/-! Only added edges that are monochromatic in the chosen fresh colouring
can cost an extra colour after reconstruction. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n k : ℕ}

private theorem chi_le_cleared (R : ER.Edges n) (G : Graph n) :
    chi G ≤ chi (cleared R G) + R.card := by
  induction R using Finset.induction_on generalizing G with
  | empty => simp [cleared]
  | @insert e R he ih =>
    let F := cleared {e} G
    have one : chi G ≤ chi F + 1 := by
      apply one_row e.1
      intro z hz hG
      exact mem_sdiff.mpr ⟨hG, fun h => hz (congrArg Prod.fst (mem_singleton.mp h))⟩
    have eq : cleared R F = cleared (insert e R) G := by
      apply Subtype.ext
      ext z
      simp only [F, cleared, mem_sdiff, mem_singleton, mem_insert, not_or]
      tauto
    have h := ih F
    rw [eq] at h
    rw [card_insert_of_notMem he]
    omega

def damaged (G F : Graph n) (f : Fin n → Fin k) : ER.Edges n :=
  (G.val \ F.val).filter fun e => f e.1 = f e.2

/-- A colouring of the fresh graph pays at most one new colour per added
monochromatic edge, even if some fresh edges were deleted. -/
theorem chi_le_damage (G F : Graph n) (f : Fin n → Fin k)
    (proper : ∀ e ∈ F.val, f e.1 ≠ f e.2) : chi G ≤ k + (damaged G F f).card := by
  have h : chi (cleared (damaged G F f) G) ≤ k := by
    apply (chi_le _ _).mpr
    refine ⟨f, fun e he hm => ?_⟩
    obtain ⟨hg, hd⟩ := mem_sdiff.mp he
    exact hd (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg, fun hf => proper e hf hm⟩, hm⟩)
  exact (chi_le_cleared _ _).trans (Nat.add_le_add_right h _)

theorem chi_le_block_cover (G : Graph n) (B : Finset (Residue.Block n))
    (cover : ∀ v, ∃ D ∈ B, v ∈ D)
    (indep : ∀ D ∈ B, Disjoint G.val (inside D)) : chi G ≤ B.card := by
  have h : chi G ≤ Fintype.card B := by
    have chosen (v : Fin n) : ∃ D : B, v ∈ D.val := by
      obtain ⟨D,hD,hv⟩ := cover v
      exact ⟨⟨D,hD⟩,hv⟩
    choose f hf using chosen
    apply (chi_le _ _).mpr
    refine ⟨fun v => Fintype.equivFin B (f v), ?_⟩
    intro e he eq
    have same := (Fintype.equivFin B).injective eq
    have he' : e ∈ inside (f e.1).val :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hf e.1, same.symm ▸ hf e.2⟩,
        (mem_filter.mp (mem_powerset.mp G.property he)).2⟩
    exact disjoint_left.mp (indep _ (f e.1).property) he he'
  simpa only [Fintype.card_coe] using h

/-- A repaired residual colouring extends by appending all the recorded
independent classes. Only the deleted residual pairs can add colours. -/
theorem chi_le_append {b : ℕ} (G : Graph n) (R : ER.Edges n)
    (T : Finset (Label n b)) (U : Finset (Label n (b+1)))
    (ht : T ⊆ seen G b) (hu : U ⊆ seen G (b+1))
    (P : Finset (Residue.Block n)) (hp : P ∈ Residue.parts (Residue.left T U) b k)
    (proper : Disjoint (cleared R G).val (Residue.internal P)) :
    chi G ≤ k + T.card + U.card + R.card := by
  let F := cleared R G
  let B := P ∪ T.image Subtype.val ∪ U.image Subtype.val
  have Tproper := (alive _ _).mp ht
  have Uproper := (alive _ _).mp hu
  have Fsub : F.val ⊆ G.val := sdiff_subset
  have hchi : chi F ≤ B.card := by
    refine chi_le_block_cover F B ?_ ?_
    · intro v
      by_cases h : v ∈ used T ∪ used U
      · rcases mem_union.mp h with hT|hU
        · obtain ⟨D,hD,hv⟩ := mem_biUnion.mp hT
          exact ⟨D.val,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hD)),hv⟩
        · obtain ⟨D,hD,hv⟩ := mem_biUnion.mp hU
          exact ⟨D.val,mem_union_right _ (mem_image_of_mem _ hD),hv⟩
      · have hv : v ∈ Residue.left T U := mem_compl.mpr h
        have eq := (mem_filter.mp hp).2.2.1
        rw [← eq] at hv
        obtain ⟨D,hD,hm⟩ := mem_biUnion.mp hv
        exact ⟨D,mem_union_left _ (mem_union_left _ hD),hm⟩
    · intro D hD
      rcases mem_union.mp hD with hD|hD
      · rcases mem_union.mp hD with hD|hD
        · exact proper.mono_right (fun e he => mem_biUnion.mpr ⟨D,hD,he⟩)
        · obtain ⟨s,hs,rfl⟩ := mem_image.mp hD
          exact (Tproper.mono_left Fsub).mono_right (fun e he => mem_biUnion.mpr ⟨s,hs,he⟩)
      · obtain ⟨s,hs,rfl⟩ := mem_image.mp hD
        exact (Uproper.mono_left Fsub).mono_right (fun e he => mem_biUnion.mpr ⟨s,hs,he⟩)
  have card : B.card ≤ k + T.card + U.card := by
    unfold B
    have internal := card_union_le P (T.image Subtype.val)
    have union := card_union_le (P ∪ T.image Subtype.val) (U.image Subtype.val)
    rw [card_image_of_injective _ Subtype.val_injective, (mem_filter.mp hp).2.1] at internal
    rw [card_image_of_injective _ Subtype.val_injective] at union
    omega
  exact (chi_le_cleared R G).trans (Nat.add_le_add_right (hchi.trans card) _)

end Response.Zigzag.Replica.FibreRepair

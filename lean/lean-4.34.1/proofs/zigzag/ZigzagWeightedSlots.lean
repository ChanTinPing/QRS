module

public import ZigzagSlotHypergeometric
import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

/-! Weighted slot assignment, by the exact injection into slot codes. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X I J : Type} [DecidableEq X] [Fintype I] [Fintype J]

theorem slotWeight_assignment_bound (V : Finset X) (S D : I → Finset X)
    (F : Equiv.Perm V → ℝ) (Fn : ∀ σ, 0 ≤ F σ) {K : ℝ} (Kn : 0 ≤ K)
    (bounds : ∀ τ : Equiv.Perm V, Slots.fits S D τ →
      (∑ σ ∈ univ.filter (fixedSlots V (univ.biUnion S) τ), F σ) ≤
        K*((V.card-(univ.biUnion S).card).factorial:ℝ)) :
    ∑ σ ∈ univ.filter (Slots.fits (V:=V) S D), F σ ≤
      K*(∏ i, ((D i).card.descFactorial (S i).card:ℝ))*((V.card-(univ.biUnion S).card).factorial:ℝ) := by
  let C := univ.filter (Slots.fits (V:=V) S D)
  let U := univ.biUnion S
  let R := (i : I) → S i ↪ D i
  let code (σ : C) (i : I) : S i ↪ D i :=
    ⟨fun x => ⟨Slots.move σ.val x,(mem_filter.mp σ.property).2 i x x.property⟩,
      fun x y h => Subtype.ext ((Slots.move σ.val).injective (congrArg Subtype.val h))⟩
  let p (r : R) := (univ : Finset C).filter (fun σ => code σ = r)
  have fib (r : R) : ∑ σ ∈ p r, F σ.val ≤ K*((V.card-U.card).factorial:ℝ) := by
    by_cases h : (p r).Nonempty
    · obtain ⟨τ,hτ⟩ := h
      have sub : (p r).image Subtype.val ⊆ univ.filter (fixedSlots V U τ.val) := by
        intro σ hσ
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hσ
        apply mem_filter.mpr ⟨mem_univ _,?_⟩
        intro v hv
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
        have e := (mem_filter.mp hs).2.trans (mem_filter.mp hτ).2.symm
        exact congrArg (fun z : R => (z i ⟨v,hi⟩).val) e
      rw [← sum_image (s:=p r) (f:=F) (fun _ _ _ _ eq => Subtype.ext eq)]
      exact (sum_le_sum_of_subset_of_nonneg sub (fun σ _ _ => Fn σ)).trans
        (bounds τ.val (mem_filter.mp τ.property).2)
    · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
      exact mul_nonneg Kn (by positivity)
  have total := sum_le_sum (s:=(univ : Finset R)) (fun r _ => fib r)
  have ef := sum_fiberwise_of_maps_to (s:=(univ : Finset C)) (t:=univ) (g:=code)
    (fun _ _ => mem_univ _) (fun σ => F σ.val)
  change ∑ r : R, (∑ σ ∈ p r, F σ.val) = ∑ σ : C, F σ.val at ef
  rw [ef,sum_const,nsmul_eq_mul,card_univ] at total
  change ∑ σ ∈ C, F σ ≤ _
  rw [← sum_attach]
  simp only [attach_eq_univ]
  unfold R at total
  simp only [Fintype.card_pi,Fintype.card_embedding_eq,Fintype.card_coe,Nat.cast_prod] at total
  convert total using 1
  ring

omit [Fintype I] [Fintype J] in
theorem cellFit_weight (V : Finset X) (column : J → Finset X) (A : Finset (CellWitness I J X))
    (dis : (A : Set (CellWitness I J X)).PairwiseDisjoint cellVertices)
    (F : Equiv.Perm V → ℝ) (Fn : ∀ σ, 0 ≤ F σ) {K : ℝ} (Kn : 0 ≤ K)
    (bounds : ∀ τ : Equiv.Perm V,
      (∑ σ ∈ univ.filter (fixedSlots V (A.biUnion cellVertices) τ), F σ) ≤
        K*((V.card-cellOccupancy A).factorial:ℝ)) :
    ∑ σ ∈ univ.filter (cellFit V column A), F σ ≤
      K*(∏ c ∈ A, cellSlotNumerator column c)*((V.card-cellOccupancy A).factorial:ℝ) := by
  let S (c : A) := cellVertices c.val
  let D (c : A) := column (cellColumn c.val)
  have C : (univ : Finset (Equiv.Perm V)).filter (cellFit V column A) =
      univ.filter (Slots.fits (V:=V) S D) := by
    ext σ
    simp only [mem_filter,mem_univ,true_and,cellFit,Slots.fits]
    exact ⟨fun h c => h c.val c.property,fun h c hc => h ⟨c,hc⟩⟩
  have U : (univ : Finset A).biUnion S = A.biUnion cellVertices := by
    ext v
    simp only [mem_biUnion,mem_univ,true_and]
    exact ⟨fun ⟨c,h⟩ => ⟨c.val,c.property,h⟩,fun ⟨c,hc,h⟩ => ⟨⟨c,hc⟩,h⟩⟩
  have e : (∏ c : A, ((D c).card.descFactorial (S c).card:ℝ)) =
      ∏ c ∈ A, cellSlotNumerator column c := prod_attach A (cellSlotNumerator column)
  have h := slotWeight_assignment_bound V S D F Fn Kn
  rw [U,cellOccupancy_union dis,← C,e] at h
  exact h (fun τ _ => bounds τ)

omit [Fintype I] [Fintype J] in
theorem fixedCellFit_weight (V S : Finset X) (τ : Equiv.Perm V) (column : J → Finset X)
    (A : Finset (CellWitness I J X)) (dis : (A : Set (CellWitness I J X)).PairwiseDisjoint cellVertices)
    (sep : Disjoint S (A.biUnion cellVertices)) (F : Equiv.Perm V → ℝ) (Fn : ∀ σ, 0 ≤ F σ)
    {K : ℝ} (Kn : 0 ≤ K) (bounds : ∀ ρ : Equiv.Perm V,
      (∑ σ ∈ univ.filter (fixedSlots V (S ∪ A.biUnion cellVertices) ρ), F σ) ≤
        K*((V.card-S.card-cellOccupancy A).factorial:ℝ)) :
    ∑ σ ∈ univ.filter (fun σ => fixedSlots V S τ σ ∧ cellFit V column A σ), F σ ≤
      K*(∏ c ∈ A, cellSlotNumerator column c)*((V.card-S.card-cellOccupancy A).factorial:ℝ) := by
  let R : S ⊕ A → Finset X
    | Sum.inl s => {s.val}
    | Sum.inr c => cellVertices c.val
  let D : S ⊕ A → Finset X
    | Sum.inl s => {Slots.move τ s.val}
    | Sum.inr c => column (cellColumn c.val)
  have C : (univ : Finset (Equiv.Perm V)).filter (fun σ => fixedSlots V S τ σ ∧ cellFit V column A σ) =
      univ.filter (Slots.fits (V:=V) R D) := by
    ext σ
    simp only [mem_filter,mem_univ,true_and]
    refine ⟨fun h => ?_,fun h => ?_⟩
    · rintro (s|c) x hx
      · exact mem_singleton.mpr ((mem_singleton.mp hx).symm ▸ h.1 s.val s.property)
      · exact h.2 c.val c.property x hx
    · refine ⟨fun v hv => ?_,fun c hc => h (Sum.inr ⟨c,hc⟩)⟩
      exact mem_singleton.mp (h (Sum.inl ⟨v,hv⟩) v (mem_singleton_self _))
  have U : (univ : Finset (S ⊕ A)).biUnion R = S ∪ A.biUnion cellVertices := by
    ext v
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨s|c,h⟩
      · exact Or.inl (mem_singleton.mp h ▸ s.property)
      · exact Or.inr ⟨c.val,c.property,h⟩
    · rintro (hs|⟨c,hc,h⟩)
      · exact ⟨Sum.inl ⟨v,hs⟩,mem_singleton_self _⟩
      · exact ⟨Sum.inr ⟨c,hc⟩,h⟩
  have e : (∏ c : S ⊕ A, ((D c).card.descFactorial (R c).card:ℝ)) =
      ∏ c ∈ A, cellSlotNumerator column c := by
    rw [Fintype.prod_sum_type]
    simp only [R,D,card_singleton,Nat.descFactorial_one,Nat.cast_one,prod_const_one,one_mul]
    exact prod_attach A (cellSlotNumerator column)
  have h := slotWeight_assignment_bound V R D F Fn Kn
  rw [U,card_union_of_disjoint sep,cellOccupancy_union dis,← Nat.sub_sub,← C,e] at h
  exact h (fun ρ _ => bounds ρ)

end Response.Zigzag.Replica.FibreRepair

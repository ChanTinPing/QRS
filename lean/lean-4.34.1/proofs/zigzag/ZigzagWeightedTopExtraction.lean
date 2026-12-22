module

public import ZigzagWeightedSlots
public import ZigzagTopMatches
import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

/-! Exact common top-class extraction with a nonnegative residual
weight in the actual slot permutations. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {X : Type} [DecidableEq X]

theorem nonnegative_sum_biUnion_le {A B : Type} [DecidableEq B] (s : Finset A)
    (f : A → Finset B) (w : B → ℝ) (wn : ∀ x, 0 ≤ w x) :
    ∑ x ∈ s.biUnion f, w x ≤ ∑ a ∈ s, ∑ x ∈ f a, w x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert,sum_insert ha]
    have eq := sum_union_inter (s₁:=f a) (s₂:=s.biUnion f) (f:=w)
    have nn : 0 ≤ ∑ x ∈ f a ∩ s.biUnion f, w x := sum_nonneg fun x _ => wn x
    linarith only [eq,nn,ih]

set_option maxHeartbeats 750000 in
theorem selectedTopMatches_weight (V : Finset X) (A cols : Finset (Finset X)) (b : ℕ)
    (hA : ∀ D ∈ A, D.card = b) (hcols : ∀ D ∈ cols, D.card = b)
    (dis : (A : Set (Finset X)).PairwiseDisjoint id)
    (F : Equiv.Perm V → ℝ) (Fn : ∀ σ, 0 ≤ F σ) {M : ℝ} (Mn : 0 ≤ M)
    (completion : ∀ τ : Equiv.Perm V, (∀ D ∈ A, D.image (Slots.move τ) ∈ cols) →
      (∑ σ ∈ univ.filter (fixedSlots V (A.biUnion id) τ), F σ) ≤ M*((V.card-b*A.card).factorial:ℝ)) :
    ∑ σ ∈ univ.filter (fun σ : Equiv.Perm V => ∀ D ∈ A, D.image (Slots.move σ) ∈ cols), F σ ≤
      M*(cols.card.descFactorial A.card:ℝ)*(b.factorial:ℝ)^A.card*((V.card-b*A.card).factorial:ℝ) := by
  let R (i : A) := i.val
  let C (f : A ↪ cols) (i : A) := (f i).val
  let witness (f : A ↪ cols) := (univ : Finset (Equiv.Perm V)).filter (Slots.fits R (C f))
  have sub : (univ.filter (fun σ : Equiv.Perm V => ∀ D ∈ A, D.image (Slots.move σ) ∈ cols)) ⊆
      (univ : Finset (A ↪ cols)).biUnion witness := by
    intro σ hσ
    let f : A ↪ cols := ⟨fun i => ⟨i.val.image (Slots.move σ),(mem_filter.mp hσ).2 _ i.property⟩,
      fun i j h => Subtype.ext (image_injective (Slots.move σ).injective (congrArg Subtype.val h))⟩
    exact mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨mem_univ _,fun _ _ h => mem_image_of_mem _ h⟩⟩
  have U : (univ : Finset A).biUnion R = A.biUnion id := by
    ext v
    simp only [mem_biUnion,mem_univ,true_and,id]
    exact ⟨fun ⟨c,h⟩ => ⟨c.val,c.property,h⟩,fun ⟨c,hc,h⟩ => ⟨⟨c,hc⟩,h⟩⟩
  have p : (A.biUnion id).card = b*A.card := by
    rw [card_biUnion dis]
    change (∑ D ∈ A, D.card) = b*A.card
    rw [sum_congr rfl (fun D hD => hA D hD)]
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have bound (f : A ↪ cols) : ∑ σ ∈ witness f, F σ ≤ M*(b.factorial:ℝ)^A.card*((V.card-b*A.card).factorial:ℝ) := by
    have s (i : A) : ((C f i).card.descFactorial (R i).card:ℝ) = b.factorial := by
      change ((f i).val.card.descFactorial i.val.card:ℝ) = b.factorial
      rw [hcols _ (f i).property,hA _ i.property,Nat.descFactorial_self]
    have h := slotWeight_assignment_bound V R (C f) F Fn Mn
    rw [U,p] at h
    refine (h ?_).trans_eq ?_
    · intro τ hτ
      refine completion τ (fun D hD => ?_)
      let i : A := ⟨D,hD⟩
      have sub : D.image (Slots.move τ) ⊆ (f i).val := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact hτ i x hx
      have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ (Slots.move τ).injective,
        hA _ hD,hcols _ (f i).property])
      rw [eq]
      exact (f i).property
    · simp only [s,prod_const,card_univ,Fintype.card_coe]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun σ _ _ => Fn σ)).trans ?_
  refine (nonnegative_sum_biUnion_le _ _ F Fn).trans ?_
  refine (sum_le_sum (fun f _ => bound f)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_coe]
  ring

set_option maxHeartbeats 750000 in
theorem topMatches_exact_weighted_le (V : Finset X) (rows cols : Finset (Finset X)) (b j : ℕ)
    (same : rows.card = cols.card) (room : b*j ≤ V.card)
    (hrows : ∀ D ∈ rows, D.card = b) (hcols : ∀ D ∈ cols, D.card = b)
    (dis : (rows : Set (Finset X)).PairwiseDisjoint id)
    (F : Equiv.Perm V → ℝ) (Fn : ∀ σ, 0 ≤ F σ) {M : ℝ} (Mn : 0 ≤ M)
    (completion : ∀ A ∈ rows.powersetCard j, ∀ τ : Equiv.Perm V,
      (∀ D ∈ A, D.image (Slots.move τ) ∈ cols) →
      (∑ σ ∈ univ.filter (fixedSlots V (A.biUnion id) τ), F σ) ≤ M*((V.card-b*j).factorial:ℝ)) :
    (∑ σ ∈ univ.filter (fun σ => (topMatches V rows cols σ).card = j), F σ)*
      (2:ℝ)^(b.choose 2*j)/(V.card.factorial:ℝ) ≤ M*topCoincidenceFactor V.card rows.card b j := by
  let G (A : Finset (Finset X)) := (univ : Finset (Equiv.Perm V)).filter
    (fun σ => ∀ D ∈ A, D.image (Slots.move σ) ∈ cols)
  have sub : (univ : Finset (Equiv.Perm V)).filter (fun σ => (topMatches V rows cols σ).card = j) ⊆
      (rows.powersetCard j).biUnion G := by
    intro σ h
    exact mem_biUnion.mpr ⟨topMatches V rows cols σ,
      mem_powersetCard.mpr ⟨filter_subset _ _,(mem_filter.mp h).2⟩,
      mem_filter.mpr ⟨mem_univ _,fun D hD => (mem_filter.mp hD).2⟩⟩
  have one (A : Finset (Finset X)) (h : A ∈ rows.powersetCard j) :
      ∑ σ ∈ G A, F σ ≤ M*(cols.card.descFactorial j:ℝ)*(b.factorial:ℝ)^j*((V.card-b*j).factorial:ℝ) := by
    obtain ⟨hsub,size⟩ := mem_powersetCard.mp h
    have hC (τ : Equiv.Perm V) (hτ : ∀ D ∈ A, D.image (Slots.move τ) ∈ cols) :
        ∑ σ ∈ univ.filter (fixedSlots V (A.biUnion id) τ), F σ ≤ M*((V.card-b*A.card).factorial:ℝ) := by
      rw [size]
      exact completion A h τ hτ
    simpa only [G,size] using selectedTopMatches_weight V A cols b (fun D hD => hrows D (hsub hD))
      hcols (fun D hD E hE neq => dis (hsub hD) (hsub hE) neq) F Fn Mn hC
  have c := (sum_le_sum_of_subset_of_nonneg sub (fun σ _ _ => Fn σ)).trans
    ((nonnegative_sum_biUnion_le _ _ F Fn).trans (sum_le_sum one))
  rw [sum_const,nsmul_eq_mul,card_powersetCard] at c
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right c (by positivity)) (by positivity)).trans_eq ?_
  rw [← same,topCoincidenceFactor,pow_mul,mul_pow]
  have a : ((V.card-b*j).factorial:ℝ)*(V.card.descFactorial (b*j):ℝ) = V.card.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial room
  have ce : (j.factorial:ℝ)*(rows.card.choose j:ℝ) = rows.card.descFactorial j := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose rows.card j).symm
  rw [← a,← ce]
  have d : (V.card.descFactorial (b*j):ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr room).ne'
  field_simp [d]

end Response.Zigzag.Replica.FibreRepair

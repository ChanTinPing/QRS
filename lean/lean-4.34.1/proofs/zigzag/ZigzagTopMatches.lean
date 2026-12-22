module

public import Response.Zigzag.Slots
public import ZigzagSparseExtraction
import Mathlib.Data.Fintype.CardEmbedding
@[expose] public section

/-! Extracting selected common top classes by their distinct row and
column slots. The bound includes all completions of the remaining slots. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Slots

variable {X : Type} [DecidableEq X]

def topMatches (V : Finset X) (rows cols : Finset (Finset X)) (σ : Equiv.Perm V) : Finset (Finset X) :=
  rows.filter (fun D => D.image (move σ) ∈ cols)

theorem selectedTopMatches_card (V : Finset X) (A cols : Finset (Finset X)) (b : ℕ)
    (hA : ∀ D ∈ A, D ⊆ V ∧ D.card = b) (hcols : ∀ D ∈ cols, D.card = b)
    (dis : (A : Set (Finset X)).PairwiseDisjoint id) :
    ((univ : Finset (Equiv.Perm V)).filter (fun σ => ∀ D ∈ A, D.image (move σ) ∈ cols)).card ≤
      cols.card.descFactorial A.card * b.factorial^A.card * (V.card - b*A.card).factorial := by
  let R (i : A) := i.val
  let C (f : A ↪ cols) (i : A) := (f i).val
  let witness (f : A ↪ cols) := (univ : Finset (Equiv.Perm V)).filter (fits R (C f))
  have sub : (univ.filter (fun σ : Equiv.Perm V => ∀ D ∈ A, D.image (move σ) ∈ cols)) ⊆
      (univ : Finset (A ↪ cols)).biUnion witness := by
    intro σ hσ
    let f : A ↪ cols := ⟨fun i => ⟨i.val.image (move σ),(mem_filter.mp hσ).2 _ i.property⟩,
      fun i j h => Subtype.ext (image_injective (move σ).injective (congrArg Subtype.val h))⟩
    exact mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨mem_univ _,fun _ _ h => mem_image_of_mem _ h⟩⟩
  have points : (univ.biUnion R).card = b*A.card := by
    rw [card_biUnion]
    · have h (i : A) : (R i).card = b := (hA _ i.property).2
      simp only [h,sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_coe,mul_comm]
    · intro i _ j _ neq
      exact dis i.property j.property (fun e => neq (Subtype.ext e))
  have bound (f : A ↪ cols) : (witness f).card ≤ b.factorial^A.card * (V.card-b*A.card).factorial := by
    have h := assignment R (C f) (V:=V) (fun i => (hA _ i.property).1)
    have s (i : A) : (C f i).card.descFactorial (R i).card = b.factorial := by
      change (f i).val.card.descFactorial i.val.card = b.factorial
      rw [hcols _ (f i).property, (hA _ i.property).2, Nat.descFactorial_self]
    simpa only [witness,s,points,prod_const,card_univ,Fintype.card_coe] using h
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum fun f _ => bound f).trans_eq ?_))
  rw [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,Fintype.card_coe,
    Fintype.card_coe,mul_assoc]

theorem topMatches_factorialMoment (V : Finset X) (rows cols : Finset (Finset X)) (b j : ℕ)
    (hrows : ∀ D ∈ rows, D ⊆ V ∧ D.card = b) (hcols : ∀ D ∈ cols, D.card = b)
    (dis : (rows : Set (Finset X)).PairwiseDisjoint id) :
    (∑ σ : Equiv.Perm V, (topMatches V rows cols σ).card.choose j) ≤
      rows.card.choose j * cols.card.descFactorial j * b.factorial^j * (V.card-b*j).factorial := by
  have select (σ : Equiv.Perm V) : (topMatches V rows cols σ).powersetCard j =
      (rows.powersetCard j).filter (fun A => ∀ D ∈ A, D.image (move σ) ∈ cols) := by
    ext A
    rw [mem_powersetCard,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨h,c⟩
      exact ⟨⟨fun D hd => (mem_filter.mp (h hd)).1,c⟩,fun D hd => (mem_filter.mp (h hd)).2⟩
    · rintro ⟨⟨h,c⟩,col⟩
      exact ⟨fun D hd => mem_filter.mpr ⟨h hd,col D hd⟩,c⟩
  simp_rw [← card_powersetCard, select]
  have eq (σ : Equiv.Perm V) :
      ((rows.powersetCard j).filter (fun A => ∀ D ∈ A, D.image (move σ) ∈ cols)).card =
      ∑ A ∈ rows.powersetCard j, if ∀ D ∈ A, D.image (move σ) ∈ cols then 1 else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _A ∈ rows.powersetCard j,
        cols.card.descFactorial j * b.factorial^j * (V.card-b*j).factorial := by
      apply sum_le_sum
      intro A hA
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hA
      rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one]
      simpa only [card] using selectedTopMatches_card V A cols b (fun D hd => hrows D (sub hd)) hcols
        (fun i hi j hj neq => dis (sub hi) (sub hj) neq)
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,card_powersetCard]; ring

theorem topMatches_exact_le (V : Finset X) (rows cols : Finset (Finset X)) (b j : ℕ)
    (same : rows.card = cols.card) (room : b*j ≤ V.card)
    (hrows : ∀ D ∈ rows, D ⊆ V ∧ D.card = b) (hcols : ∀ D ∈ cols, D.card = b)
    (dis : (rows : Set (Finset X)).PairwiseDisjoint id) :
    (((univ : Finset (Equiv.Perm V)).filter (fun σ => (topMatches V rows cols σ).card = j)).card:ℝ) *
      (2:ℝ)^(b.choose 2*j)/(V.card.factorial:ℝ) ≤ topCoincidenceFactor V.card rows.card b j := by
  have size : ((univ : Finset (Equiv.Perm V)).filter (fun σ => (topMatches V rows cols σ).card = j)).card ≤
      (∑ σ : Equiv.Perm V, (topMatches V rows cols σ).card.choose j) := by
    have eq : ((univ : Finset (Equiv.Perm V)).filter (fun σ => (topMatches V rows cols σ).card = j)).card =
        ∑ σ : Equiv.Perm V, if (topMatches V rows cols σ).card = j then 1 else 0 := by
      rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one]
    rw [eq]
    refine sum_le_sum fun σ _ => ?_
    split
    · rename_i h
      rw [h,Nat.choose_self]
    · exact Nat.zero_le _
  have count := size.trans (topMatches_factorialMoment V rows cols b j hrows hcols dis)
  have co : _ ≤ (((rows.card.choose j) * cols.card.descFactorial j * b.factorial^j *
      (V.card-b*j).factorial : ℕ):ℝ) := Nat.cast_le.mpr count
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right co
    (by positivity)) (by positivity)).trans_eq ?_
  rw [← same,topCoincidenceFactor,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,pow_mul,mul_pow]
  have a : ((V.card-b*j).factorial:ℝ)* V.card.descFactorial (b*j) = V.card.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial room
  have choose_eq : (j.factorial:ℝ)*rows.card.choose j = rows.card.descFactorial j := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose rows.card j).symm
  rw [← a, ← choose_eq]
  field_simp [show (V.card.descFactorial (b*j):ℝ) ≠ 0 by
    exact_mod_cast (Nat.descFactorial_pos.mpr room).ne']

end Response.Zigzag.Replica.FibreRepair

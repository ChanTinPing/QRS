module

public import ZigzagRepairNextAssign
@[expose] public section

/-! Sum over the common blocks and slots before using the residual estimate. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {V : Block n} {P Q T : Finset (Block n)} {g m : ℕ} {D : ℝ}

def slotWays (T : Finset (Block n)) := ∏ A ∈ T, A.card.factorial

set_option maxHeartbeats 1100000 in
theorem large_extraction (p : Shape P b g) (q : Shape Q b g) (w : SlotScale b m D)
    (qv : ∀ A ∈ Q, A ⊆ V) (tp : T ⊆ P) (sv : T.biUnion id ⊆ V)
    (Ω : Finset (Equiv.Perm V))
    (common : ∀ σ ∈ Ω, P ∩ rename σ.symm Q = T)
    (ok : ∀ σ ∈ Ω, Separated P (rename σ.symm Q) m D) :
    (∑ σ ∈ Ω, (2:ℝ)^(internal P ∩ internal (rename σ.symm Q)).card) ≤
      (matchingWays b Q T:ℝ) * ((2:ℝ)^(internal T).card * exp (slotExponent b D) *
      (slotWays T:ℝ) * (V.card-(T.biUnion id).card).factorial) := by
  let R (i : T) := i.val
  let C (f : T ↪ Q) (i : T) := (f i).val
  let witness (f : T ↪ Q) := (univ : Finset (Equiv.Perm V)).filter (Slots.fits R (C f))
  let G (σ : Equiv.Perm V) := (2:ℝ)^(internal P ∩ internal (rename σ.symm Q)).card
  let F (σ : Equiv.Perm V) := if σ ∈ Ω then G σ else 0
  have Fn : ∀ σ, 0 ≤ F σ := by intro σ; unfold F G; split <;> positivity
  let M := (2:ℝ)^(internal T).card * exp (slotExponent b D)
  have Mn : 0 ≤ M := by unfold M; positivity
  have sub : Ω ⊆ (sameSizes Q T).biUnion witness := by
    intro σ hσ
    have go (i : T) : i.val.image (Slots.move σ) ∈ Q := by
      have hi : i.val ∈ P ∩ rename σ.symm Q := by rw [common σ hσ]; exact i.property
      obtain ⟨A,ha,e⟩ := mem_image.mp (mem_inter.mp hi).2
      rw [← e]
      have rev := Slots.reverse_block (V:=V) σ.symm A
      rw [Equiv.symm_symm] at rev
      rw [rev]
      exact ha
    let f : T ↪ Q := ⟨fun i => ⟨i.val.image (Slots.move σ),go i⟩,
      fun i j h => Subtype.ext (image_injective (Slots.move σ).injective (congrArg Subtype.val h))⟩
    refine mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_filter.mpr ⟨mem_univ _,fun _ _ h => mem_image_of_mem _ h⟩⟩
    exact fun i => card_image_of_injective i.val (Slots.move σ).injective
  have U : (univ : Finset T).biUnion R = T.biUnion id := by
    ext v
    simp only [mem_biUnion,mem_univ,true_and,id]
    exact ⟨fun ⟨c,h⟩ => ⟨c.val,c.property,h⟩,fun ⟨c,hc,h⟩ => ⟨⟨c,hc⟩,h⟩⟩
  have bound (f : T ↪ Q) (hf : f ∈ sameSizes Q T) :
      ∑ σ ∈ witness f, F σ ≤ M*(slotWays T:ℝ)*((V.card-(T.biUnion id).card).factorial:ℝ) := by
    have same := (mem_filter.mp hf).2
    have e : (∏ i : T, ((C f i).card.descFactorial (R i).card:ℝ)) = slotWays T := by
      unfold slotWays
      rw [Nat.cast_prod]
      refine Eq.trans ?_ (prod_attach T (fun E => (E.card.factorial:ℝ)))
      refine prod_congr rfl fun i _ => ?_
      change ((f i).val.card.descFactorial i.val.card:ℝ) = i.val.card.factorial
      rw [same i,Nat.descFactorial_self]
    have h := slotWeight_assignment_bound V R (C f) F Fn Mn
    rw [U,e] at h
    apply h
    intro τ hτ
    have tq : rename τ T ⊆ Q := by
      intro A ha
      obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
      let i : T := ⟨B,hb⟩
      have sub' : B.image (Slots.move τ) ⊆ (f i).val := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact hτ i x hx
      have eq := eq_of_subset_of_card_le sub' (by
        rw [card_image_of_injective _ (Slots.move τ).injective,same i])
      rw [eq]
      exact (f i).property
    unfold F
    rw [← sum_filter]
    exact large_fixed p q w qv tp sv τ tq _
      (fun _ hσ => (mem_filter.mp (mem_filter.mp hσ).1).2)
      (fun σ hσ => common σ (mem_filter.mp hσ).2) (fun σ hσ => ok σ (mem_filter.mp hσ).2)
  have eq : ∑ σ ∈ Ω, G σ = ∑ σ ∈ Ω, F σ :=
    sum_congr rfl fun _ h => (by simp only [F,h,↓reduceIte])
  refine eq.le.trans ((sum_le_sum_of_subset_of_nonneg sub (fun σ _ _ => Fn σ)).trans ?_)
  refine (nonnegative_sum_biUnion_le _ _ F Fn).trans ((sum_le_sum bound).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sameSizes_card (p.sub tp).cap)) (by positivity)

#print axioms large_extraction
end Witness

end Response.Zigzag.Replica.FibreRepair

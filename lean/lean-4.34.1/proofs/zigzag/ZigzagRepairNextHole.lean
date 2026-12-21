module

public import ZigzagRepairNextLarge
@[expose] public section

/-! Conditional graphs pay only for the new holes, those in the
second placement but not forced by the first. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {U V : Block n} {P Q : Finset (Block n)} {upper : Bool}
variable {g m H : ℕ} {D : ℝ} {E : ER.Edges n}

def holeMult (P Q : Finset (Block n)) (E : ER.Edges n) :=
  (2:ℝ)^((internal Q \ internal P) ∩ E).card

theorem holeMult_eq (P Q : Finset (Block n)) (E : ER.Edges n) :
    (2:ℝ)^(internal Q).card / 2^(internal Q \ (internal P ∪ E)).card =
      holeMult P Q E * (2:ℝ)^(internal P ∩ internal Q).card := by
  have p := card_sdiff_add_card_inter (internal Q) (internal P)
  have q := card_sdiff_add_card_inter (internal Q \ internal P) E
  have u : (internal Q \ internal P) \ E = internal Q \ (internal P ∪ E) := by
    ext x
    simp only [mem_sdiff,mem_union]
    tauto
  rw [u] at q
  rw [inter_comm] at p
  unfold holeMult
  rw [div_eq_iff (by positivity),←pow_add,←pow_add]
  exact congrArg ((2:ℝ)^·) (by omega)

theorem holeMult_le (count : Q.card = P.card)
    (legal : ∀ A ∈ Q, (inside A ∩ E).card ≤ 1)
    (cap : (internal Q ∩ E).card ≤ H) :
    holeMult P Q E ≤ surcharge P Q H := by
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  refine le_min ((card_le_card (inter_subset_inter sdiff_subset (Subset.refl E))).trans cap) ?_
  have sub : ((internal Q \ internal P) ∩ E) ⊆ (Q \ (P ∩ Q)).biUnion (fun A => inside A ∩ E) := by
    intro e he
    obtain ⟨h,hE⟩ := mem_inter.mp he
    obtain ⟨m,n⟩ := mem_sdiff.mp h
    obtain ⟨A,ha,he'⟩ := mem_biUnion.mp m
    refine mem_biUnion.mpr ⟨A,mem_sdiff.mpr ⟨ha,fun q => ?_⟩,mem_inter.mpr ⟨he',hE⟩⟩
    exact n (mem_biUnion.mpr ⟨A,(mem_inter.mp q).1,he'⟩)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g:=fun _ => 1) (fun A ha => legal _ (mem_sdiff.mp ha).1)).trans_eq ?_
  rw [sum_const,Nat.nsmul_eq_mul,mul_one,card_sdiff_of_subset inter_subset_right,
    card_sdiff_of_subset inter_subset_left,count]


theorem conditional_sum
    (p : Shape P b g) (q : Shape Q b g) (w : SlotScale b m D)
    (pr : Profile P b upper) (wide : Wide b (points P))
    (pv : ∀ A ∈ P, A ⊆ U) (qv : ∀ A ∈ Q, A ⊆ V)
    (su : U.card = points P) (sv : V.card = points P)
    (eq : ∀ i, (classes P i).card = (classes Q i).card)
    (Ω : Finset (Equiv.Perm V))
    (ok : ∀ σ ∈ Ω, Separated P (rename σ.symm Q) m D)
    (large : ∀ σ ∈ Ω, (points P:ℝ) ≤ 16*b*(shared P (rename σ.symm Q)).card)
    (legal : ∀ σ ∈ Ω, ∀ A ∈ rename σ.symm Q, (inside A ∩ E).card ≤ 1)
    (cap : ∀ σ ∈ Ω, (internal (rename σ.symm Q) ∩ E).card ≤ H) :
    (∑ σ ∈ Ω, (2:ℝ)^(internal (rename σ.symm Q)).card /
      2^(internal (rename σ.symm Q) \ (internal P ∪ E)).card) ≤
      V.card.factorial * largeBound P b H D (U \ V).card := by
  have count : Q.card = P.card := by
    rw [←classes_total p.cap,←classes_total q.cap]
    exact sum_congr rfl fun i _ => (eq i).symm
  simp_rw [holeMult_eq]
  exact large_sum p q w pr wide pv qv su sv eq Ω ok large _
    (fun σ hσ => holeMult_le ((rename_card _ _ _).trans count) (legal σ hσ) (cap σ hσ))

#print axioms conditional_sum
end Witness

end Response.Zigzag.Replica.FibreRepair

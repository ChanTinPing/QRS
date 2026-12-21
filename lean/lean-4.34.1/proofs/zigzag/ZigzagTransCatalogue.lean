module

public import ZigzagTransBernoulli
@[expose] public section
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


abbrev Claim (n : ℕ) := Pair n × Block n × Pair n

def slots (P : Finset (Block n)) :=
  P.biUnion (fun D => ({D} : Finset (Block n)) ×ˢ D.offDiag)

def catalogue (H : ER.Edges n) (P : Finset (Block n)) : Finset (Claim n) := H ×ˢ slots P

def incompatible (H : ER.Edges n) (P : Finset (Block n)) (i : Claim n) :=
  (catalogue H P).filter fun j =>
    i ≠ j ∧ (¬Disjoint (ends j.1) (ends i.1) ∨ j.2.1 = i.2.1)

theorem in_slots {D : Block n} {e : Pair n} : (D,e) ∈ slots P ↔
    D ∈ P ∧ e.1 ∈ D ∧ e.2 ∈ D ∧ e.1 ≠ e.2 := by
  simp [slots,mem_offDiag]

theorem slot_size (hp : P ∈ parts V b k) :
    (slots P).card = 2*(internal P).card := by
  rw [slots,card_biUnion,internal_card hp,mul_sum]
  · refine sum_congr rfl fun D _ => ?_
    rw [card_product,card_singleton,one_mul,offDiag_card]
    have z := Nat.descFactorial_eq_factorial_mul_choose D.card 2
    rw [show Nat.factorial 2 = 2 from rfl] at z
    rw [← z]
    simp [Nat.descFactorial,Nat.sub_mul]
  intro D _ D' _ ne
  exact disjoint_left.mpr fun _ a b => ne
    ((mem_singleton.mp (mem_product.mp a).1).symm.trans (mem_singleton.mp (mem_product.mp b).1))

theorem catalogue_size (hp : P ∈ parts V b k) (H : ER.Edges n) :
    (catalogue H P).card = H.card*(2*(internal P).card) := by rw [catalogue,card_product,slot_size hp]

def degreeBound (b : ℕ) (P : Finset (Block n)) (H : ER.Edges n) (d : ℝ) :=
  2*d*(2*(internal P).card) + H.card*(b:ℝ)^2

theorem incomp_bound (hp : P ∈ parts V b k) {d : ℝ} (hd : Degree H d)
    (hv : H ⊆ inside V) (i : Claim n) (hi : i ∈ catalogue H P) :
    ((incompatible H P i).card:ℝ) ≤ degreeBound b P H d := by
  let A := H.filter (fun e => ¬Disjoint (ends e) (ends i.1))
  let D := i.2.1
  let W := ({D} : Finset (Block n)) ×ˢ D.offDiag
  have sub : incompatible H P i ⊆ (A ×ˢ slots P) ∪ (H ×ˢ W) := by
    intro j hj
    obtain ⟨hc,_,h⟩ := mem_filter.mp hj
    obtain ⟨hh,hs⟩ := mem_product.mp hc
    rcases h with h|h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hh,h⟩,hs⟩)
    refine mem_union_right _ (mem_product.mpr ⟨hh,mem_product.mpr ⟨mem_singleton.mpr h,?_⟩⟩)
    have he : j.2.2 ∈ j.2.1.offDiag := mem_offDiag.mpr (in_slots.mp hs).2
    rw [h] at he
    exact he
  have hb : D.card ≤ b := (mem_Ico.mp (mem_filter.mp
    (mem_powerset.mp (mem_filter.mp hp).1 (in_slots.mp (mem_product.mp hi).2).1)).2).2.le
  have hw : W.card ≤ b^2 := by
    rw [card_product,card_singleton,one_mul]
    have sub' : D.offDiag ⊆ D ×ˢ D := fun _ h => mem_product.mpr
      ⟨(mem_offDiag.mp h).1,(mem_offDiag.mp h).2.1⟩
    exact (card_le_card sub').trans (by rw [card_product,← sq]; exact Nat.pow_le_pow_left hb _)
  have a : (A.card:ℝ) ≤ 2*d := by
    have ha := total_touched hd (ends i.1)
    rw [end_size (inside_subset _ (hv (mem_product.mp hi).1)),Nat.cast_ofNat] at ha
    exact ha
  refine le_trans (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))) ?_
  rw [card_product,card_product,slot_size hp]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_right a (by positivity))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hw) (by positivity))
#print axioms incomp_bound

end Response.Zigzag.Replica.FibreRepair.Transition
end

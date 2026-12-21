module

public import ZigzagRepairNextProfiles
public import ZigzagPositiveBatch
@[expose] public section

/-! Matching distance after deleting all common labels. Work with a
single set of blocks covering both adjacent label sizes. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

abbrev Menu (n : ℕ) := Finset (Block n)
def cover (P : Menu n) := P.biUnion id
def residue (P : Menu n) := (cover P)ᶜ

structure Match (Y : Menu n) (b : ℕ) (P : Menu n) : Prop where
  sub : P ⊆ Y
  dis : (P : Set (Block n)).PairwiseDisjoint id
  lo : ∀ A ∈ P, b ≤ A.card
  hi : ∀ A ∈ P, A.card ≤ b+1
  room : 16*(b+1)*P.card ≤ n

def Packing (Y : Menu n) (b : ℕ) :=
  ∀ P Q, Match Y b P → Match Y b Q → Disjoint P Q → P.card = Q.card → 0 < P.card →
    2*(cover P ∩ cover Q).card ≤ b * P.card

variable {P Q T Y : Menu n}

theorem Match.shrink (m : Match Y b P) (h : T ⊆ P) : Match Y b T :=
  ⟨h.trans m.sub,fun _ ha _ hb => m.dis (h ha) (h hb),
    fun _ ha => m.lo _ (h ha),fun _ ha => m.hi _ (h ha),
    (Nat.mul_le_mul_left _ (card_le_card h)).trans m.room⟩

theorem Match.bounds (m : Match Y b P) :
    b * P.card ≤ (cover P).card ∧ (cover P).card ≤ (b+1)*P.card := by
  rw [cover,card_biUnion m.dis]
  constructor
  · simpa only [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,id] using sum_le_sum m.lo
  simpa only [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,id] using sum_le_sum m.hi

theorem outside (p : Match Y b P) :
    cover (P \ Q) \ cover (Q \ P) ⊆ residue Q \ residue P := by
  intro x hx
  obtain ⟨u,v⟩ := mem_sdiff.mp hx
  obtain ⟨A,ha,ax⟩ := mem_biUnion.mp u
  obtain ⟨hp,hq⟩ := mem_sdiff.mp ha
  have xp : x ∈ cover P := mem_biUnion.mpr ⟨A,hp,ax⟩
  refine mem_sdiff.mpr ⟨mem_compl.mpr ?_,fun he => mem_compl.mp he xp⟩
  intro e
  obtain ⟨B,hb,bx⟩ := mem_biUnion.mp e
  by_cases h : B ∈ P
  · exact disjoint_left.mp (p.dis hp h (fun e => hq (e.symm ▸ hb))) ax bx
  exact v (mem_biUnion.mpr ⟨B,mem_sdiff.mpr ⟨hb,h⟩,bx⟩)

theorem diff_card (h : P.card = Q.card) : (P \ Q).card = (Q \ P).card := by
  have u := card_sdiff_add_card_inter P Q
  have v := card_sdiff_add_card_inter Q P
  rw [inter_comm] at v
  omega

theorem Packing.dist (s : Packing Y b) (p : Match Y b P) (q : Match Y b Q)
    (h : P.card = Q.card) : b * (P \ Q).card ≤ 2*(residue P \ residue Q).card := by
  have e := diff_card h
  rcases Nat.eq_zero_or_pos (Q \ P).card with a|a
  · rw [e,a,Nat.mul_zero]; exact Nat.zero_le _
  have bq := q.shrink (T:=Q \ P) sdiff_subset
  have r := s _ _ bq (p.shrink sdiff_subset)
    (disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).1) e.symm a
  have l := bq.bounds.1
  have u := card_le_card (outside (Q:=P) q)
  have v := card_sdiff_add_card_inter (cover (Q \ P)) (cover (P \ Q))
  rw [e]
  omega

#print axioms Packing.dist
end Distance

end Response.Zigzag.Replica.FibreRepair

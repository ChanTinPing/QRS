module

public import ZigzagRepairNextBoost
@[expose] public section

/-! A pair of disjoint matchings may reuse some graph edges. Once
different labels have at most two vertices in common, the number of
reused edges is bounded by half the occupied vertices. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

variable {P Q Y : Menu n}

def crosses (P Q : Menu n) := ∀ A ∈ P, ∀ B ∈ Q, (A ∩ B).card ≤ 2

def rent (b : ℕ) : ℝ := 2^(b/2+1)

theorem common_edges (p : Match Y b P) (q : Match Y b Q) (c : crosses P Q) :
    (internal P ∩ internal Q).card ≤ (b/2+1)*P.card := by
  let cells := P ×ˢ Q
  let f (z : Block n × Block n) := z.1 ∩ z.2
  have d : (cells : Set (Block n × Block n)).PairwiseDisjoint f := by
    intro z hz t ht ne
    obtain ⟨a,u⟩ := mem_product.mp hz
    obtain ⟨r,v⟩ := mem_product.mp ht
    by_cases h : z.1 = t.1
    · exact (q.dis u v (fun e => ne (Prod.ext h e))).mono inter_subset_right inter_subset_right
    exact (p.dis a r h).mono inter_subset_left inter_subset_left
  have sub : internal P ∩ internal Q ⊆ cells.biUnion (fun z => inside (f z)) := by
    intro e he
    obtain ⟨a,u⟩ := mem_inter.mp he
    obtain ⟨A,hA,ha⟩ := mem_biUnion.mp a
    obtain ⟨B,hB,hb⟩ := mem_biUnion.mp u
    refine mem_biUnion.mpr ⟨(A,B),mem_product.mpr ⟨hA,hB⟩,?_⟩
    exact (inside_inter A B).symm ▸ mem_inter.mpr ⟨ha,hb⟩
  have sub' : cells.biUnion f ⊆ cover P := by
    intro x hx
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨_,(mem_product.mp hz).1,(mem_inter.mp h).1⟩
  have one (z : Block n × Block n) (hz : z ∈ cells) :
      2 * (inside (f z)).card ≤ (f z).card := by
    have h : (f z).card ≤ 2 := c _ (mem_product.mp hz).1 _ (mem_product.mp hz).2
    rw [inside_size]
    interval_cases e : (f z).card <;> decide
  have hh := sum_le_sum one
  rw [←mul_sum,←card_biUnion d] at hh
  have h := (Nat.mul_le_mul_left 2 ((card_le_card sub).trans card_biUnion_le)).trans
    (hh.trans ((card_le_card sub').trans p.bounds.2))
  have u := Nat.mul_le_mul_right P.card (show b+1 ≤ 2*(b/2+1) by omega)
  rw [mul_assoc] at u
  omega

theorem price_prod (p : Match Y b P) :
    (∏ A ∈ P, price A) = 1 / (2:ℝ)^(internal P).card := by
  rw [← pairColumns_eq_internal _ p.dis]
  unfold pairColumns price
  rw [← attach_eq_univ,sum_attach _ (fun A : Block n => A.card.choose 2),
    prod_div_distrib,prod_const_one,prod_pow_eq_pow_sum]

theorem pair_cost (p : Match Y b P) (q : Match Y b Q) (c : crosses P Q) :
    1 / (2:ℝ)^(internal P ∪ internal Q).card ≤
      (∏ A ∈ P, price A) * (∏ A ∈ Q, price A) * (rent b)^P.card := by
  rw [price_prod p,price_prod q,rent,←pow_mul]
  have e := card_union_add_card_inter (internal P) (internal Q)
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (common_edges p q c)
  rw [div_mul_div_comm,one_mul,←pow_add,←e,pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  exact le_of_eq (by field_simp)

#print axioms pair_cost
end Distance

end Response.Zigzag.Replica.FibreRepair

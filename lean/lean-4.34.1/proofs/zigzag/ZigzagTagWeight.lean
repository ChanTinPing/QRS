module

public import ZigzagRepairEdgeField
@[expose] public section

/-! The private-tag representation of the sparse weight with a signed
edge field. Forced tags factor out of the expectation, and dropping the
other tags with several forced pairs gives the pair envelope. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n : ℕ} {I : Type*}

def tagPenalty (T : Finset I) (E : I → ER.Edges n) (γ : I → ℝ) (G : Graph n) : ℝ :=
  exp (-∑ i ∈ T, γ i * Zigzag.miss (E i) G)

theorem tagPenalty_product (T : Finset I) (E : I → ER.Edges n) (γ : I → ℝ) (G : Graph n) :
    tagPenalty T E γ G = ∏ i ∈ T, (1+(exp (-γ i)-1)*Zigzag.miss (E i) G) := by
  rw [tagPenalty, ← sum_neg_distrib, exp_sum]
  refine prod_congr rfl fun i _ => ?_
  unfold Zigzag.miss
  split <;> simp

private theorem product_miss (A : Finset I) (E : I → ER.Edges n) (G : Graph n) :
    (∏ i ∈ A, Zigzag.miss (E i) G) = Zigzag.miss (A.biUnion E) G := by
  induction A using Finset.induction_on with
  | empty => simp [Zigzag.miss]
  | @insert i T hi h => rw [prod_insert hi, h, biUnion_insert, miss_union]

theorem tagged_field_expand (R : ER.Edges n) (θ : Fin n × Fin n → ℝ) (T : Finset I)
    (E : I → ER.Edges n) (γ : I → ℝ) :
    (∑ G, fieldTerm R θ G * tagPenalty T E γ G) =
      ∑ A ∈ T.powerset, (∏ i ∈ A, (exp (-γ i)-1)) * fieldNormaliser (R ∪ A.biUnion E) θ := by
  have expand (G : Graph n) :
      tagPenalty T E γ G = ∑ A ∈ T.powerset,
        (∏ i ∈ A, (exp (-γ i)-1)) * Zigzag.miss (A.biUnion E) G := by
    rw [tagPenalty_product, show (∏ i ∈ T, (1+(exp (-γ i)-1)*Zigzag.miss (E i) G)) =
        ∏ i ∈ T, ((exp (-γ i)-1)*Zigzag.miss (E i) G+1) by simp only [add_comm], prod_add]
    simp only [prod_const_one,mul_one,prod_mul_distrib,product_miss]
  simp_rw [expand,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  have mul_eq (G : Graph n) : fieldTerm R θ G *
      ((∏ i ∈ A, (exp (-γ i)-1))*Zigzag.miss (A.biUnion E) G) =
      (∏ i ∈ A, (exp (-γ i)-1))*fieldTerm (R ∪ A.biUnion E) θ G := by
    unfold fieldTerm
    rw [← miss_union]
    ring
  simp_rw [mul_eq, ← mul_sum, fieldTerm_sum]

def forcedTags (R : ER.Edges n) (T : Finset I) (E : I → ER.Edges n) : Finset I :=
  T.filter (fun i => E i ⊆ R)

def genericTags (R : ER.Edges n) (T : Finset I) (E : I → ER.Edges n) : Finset I :=
  (T \ forcedTags R T E).filter (fun i => (E i ∩ R).card ≤ 1)

theorem tagged_field_forced (R : ER.Edges n) (θ : Fin n × Fin n → ℝ) (T : Finset I)
    (E : I → ER.Edges n) (γ : I → ℝ) (G : Graph n) :
    fieldTerm R θ G * tagPenalty T E γ G = exp (-∑ i ∈ forcedTags R T E, γ i) *
      (fieldTerm R θ G * tagPenalty (T \ forcedTags R T E) E γ G) := by
  by_cases h : Disjoint G.val R
  · have one (i : I) (hi : i ∈ forcedTags R T E) : Zigzag.miss (E i) G = 1 :=
      ite_eq_left (h.mono_right (mem_filter.mp hi).2)
    have sum := sum_sdiff (f:=fun i => γ i * Zigzag.miss (E i) G) (filter_subset (fun i => E i ⊆ R) T)
    change (∑ i ∈ T \ forcedTags R T E, _) + (∑ i ∈ forcedTags R T E, _) = _ at sum
    rw [tagPenalty, tagPenalty, ← sum, neg_add, exp_add]
    have c := sum_congr rfl (fun i hi => show γ i * Zigzag.miss (E i) G = γ i by rw [one i hi,mul_one])
    rw [c]
    ring
  · simp [fieldTerm,Zigzag.miss,h]

theorem tagged_field_envelope (R : ER.Edges n) (θ : Fin n × Fin n → ℝ) (T : Finset I)
    (E : I → ER.Edges n) (γ : I → ℝ) (nonneg : ∀ i, 0 ≤ γ i) (G : Graph n) :
    fieldTerm R θ G * tagPenalty T E γ G ≤
      exp (-∑ i ∈ forcedTags R T E, γ i) * (fieldTerm R θ G * tagPenalty (genericTags R T E) E γ G) := by
  rw [tagged_field_forced]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (by unfold fieldTerm Zigzag.miss; split <;> positivity)
  refine exp_le_exp.mpr (neg_le_neg (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_))
  intro i _ _
  apply mul_nonneg (nonneg i)
  unfold Zigzag.miss
  split <;> positivity

theorem field_normaliser_tag_ratio (R S : ER.Edges n) (θ : Fin n × Fin n → ℝ)
    (legal : S ⊆ ER.pairs n) :
    fieldNormaliser (R ∪ S) θ / fieldNormaliser R θ =
      ∏ e ∈ S \ R, (1+exp (θ e))⁻¹ := by
  have dis : Disjoint (ER.pairs n \ (R ∪ S)) (S \ R) := disjoint_left.mpr fun e h k =>
    (mem_sdiff.mp h).2 (mem_union_right _ (mem_sdiff.mp k).1)
  have cover : (ER.pairs n \ (R ∪ S)) ∪ (S \ R) = ER.pairs n \ R := by
    ext e
    simp only [mem_union,mem_sdiff,not_or]
    have ok := @legal e
    tauto
  have denom : 0 < fieldNormaliser (R ∪ S) θ := prod_pos fun e _ => by positivity
  unfold fieldNormaliser at denom ⊢
  rw [← cover, prod_union dis, prod_inv_distrib]
  field_simp

end Response.Zigzag.Replica.FibreRepair

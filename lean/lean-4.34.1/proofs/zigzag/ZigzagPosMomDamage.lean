module

public import ZigzagTermDamage
@[expose] public section

/-! Signed fields only give useful absence control for small
sets of edges. In the prefix calculation of ZigzagTermDamage the
query lies entirely inside one label, so local control suffices. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
namespace CountGate
variable {n b k : ℕ}

structure LocalAbsence (b : ℕ) (F : ER.Edges n) (ν : Graph n → ℝ) : Prop where
  nonneg : ∀ X, 0 ≤ ν X
  absence : ∀ S : ER.Edges n, S ⊆ ER.pairs n → Disjoint S F → S.card ≤ b.choose 2 →
    (∑ X ∈ (univ : Finset (Graph n)).filter (fun X => Disjoint X.val S), ν X) ≤
      1 / (2:ℝ)^S.card

private def freshBit (X : Graph n) (e : Edge n) : Bool := decide (e ∈ X.val)

private def beforeOutside (pre : List (Edge n)) (F : ER.Edges n) (t : Label n b) : ER.Edges n :=
  (inside t.val ∩ pre.toFinset) \ F

private theorem edgeDamage_le (Y : Finset (Label n b)) (pre post : List (Edge n))
    (e : Edge n) (F : ER.Edges n) (X : Graph n)
    (free : FreeEdges Y (pre ++ e::post) ∅ (Zigzag.holes Y)) :
    edgeDamage Y (pre ++ e::post) e X ≤ ∑ t ∈ (univ : Finset (Label n b)).filter
      (fun t => e ∈ inside t.val),
        if Disjoint X.val (beforeOutside pre F t) then
          1 / (2:ℝ)^(required Y pre.toFinset e t).card else 0 := by
  by_cases hx : e ∈ X.val
  · unfold edgeDamage
    simp only [hx, not_true_eq_false, and_false, ite_false, sum_const_zero, zero_div]
    exact sum_nonneg fun _ _ => by split <;> positivity
  have hbit : freshBit X e = false := decide_eq_false hx
  have step := add_probability_le_prefix Y pre post ∅ (Zigzag.holes Y) e (freshBit X) hbit free
  refine (show edgeDamage Y (pre ++ e::post) e X ≤ _ by
    simp only [edgeDamage, hx, not_false_eq_true, and_true]
    exact step).trans ?_
  let valid := (univ : Finset (Label n b)).filter fun t => e ∈ inside t.val
  let pass := valid.filter fun t => Disjoint X.val (beforeOutside pre F t)
  let C := candidates Y (freshPresent pre (freshBit X)) e
  have sub : C ⊆ pass := by
    intro t ht
    obtain ⟨_,_,hit,dis⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hit⟩,disjoint_left.mpr ?_⟩
    intro f hX hf
    have legs := mem_inter.mp (mem_sdiff.mp hf).1
    exact disjoint_left.mp dis
      (mem_filter.mpr ⟨legs.2, decide_eq_true hX⟩) legs.1
  have eq (t : Label n b) : required Y (Zigzag.holes Y ∪ pre.toFinset) e t =
      required Y pre.toFinset e t := by
    ext f
    simp only [required, mem_sdiff, mem_union]
    tauto
  simp only [prefixBound, empty_union, eq, ← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

private theorem candidate_cost_le (Y : Finset (Label n b)) (pre : List (Edge n)) {e : Edge n}
    (F : ER.Edges n) (he : e ∈ F) (t : Label n b) :
    (1 / (2:ℝ)^(required Y pre.toFinset e t).card) *
      (1 / (2:ℝ)^(beforeOutside pre F t).card) ≤
      Hazard.prob Y t * (2:ℝ)^(F ∩ inside t.val).card := by
  let H := Hazard.free Y t
  let D := H \ F
  let R := required Y pre.toFinset e t
  let S := beforeOutside pre F t
  have sub : D ⊆ R ∪ S := by
    intro z hz
    have ⟨hh,hf⟩ : z ∈ H ∧ z ∉ F := mem_sdiff.mp hz
    have ⟨hi,hy⟩ : z ∈ inside t.val ∧ z ∉ Zigzag.holes Y := mem_sdiff.mp hh
    by_cases past : z ∈ pre.toFinset
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hi,past⟩,hf⟩)
    · apply mem_union_left _
      refine mem_sdiff.mpr ⟨hi, ?_⟩
      simp only [mem_union, mem_singleton, not_or]
      exact ⟨⟨hy,past⟩,fun eq => hf (eq.symm ▸ he)⟩
  have card : D.card ≤ R.card + S.card := (card_le_card sub).trans (card_union_le _ _)
  change (1 / (2:ℝ)^R.card) * (1 / (2:ℝ)^S.card) ≤ _
  rw [div_mul_div_comm, one_mul, ← pow_add]
  refine (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) card)).trans ?_
  have eq : 1 / (2:ℝ)^D.card = Hazard.prob Y t * (2:ℝ)^(H ∩ F).card := by
    unfold Hazard.prob
    change _ = (1/(2:ℝ)^H.card) * (2:ℝ)^(H ∩ F).card
    rw [← card_sdiff_add_card_inter H F, pow_add]
    change 1 / (2:ℝ)^D.card =
      1 / ((2:ℝ)^D.card * (2:ℝ)^(H ∩ F).card) * (2:ℝ)^(H ∩ F).card
    field_simp
  rw [eq]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_le_card ?_)) (by
    unfold Hazard.prob
    positivity)
  intro z hz
  exact mem_inter.mpr ⟨(mem_inter.mp hz).2, (mem_sdiff.mp (mem_inter.mp hz).1).1⟩

private theorem mean_edgeDamage_le (Y : Finset (Label n b)) (pre post : List (Edge n))
    (e : Edge n) (F : ER.Edges n) (he : e ∈ F)
    (free : FreeEdges Y (pre ++ e::post) ∅ (Zigzag.holes Y)) (ν : Graph n → ℝ)
    (dom : LocalAbsence b F ν) :
    (∑ X, ν X * edgeDamage Y (pre ++ e::post) e X) ≤
      ∑ t ∈ (univ : Finset (Label n b)).filter (fun t => e ∈ inside t.val),
        Hazard.prob Y t * (2:ℝ)^(F ∩ inside t.val).card := by
  let S := beforeOutside (b:=b) pre F
  let C := (univ : Finset (Label n b)).filter (fun t => e ∈ inside t.val)
  let p (t : Label n b) := 1 / (2:ℝ)^(required Y pre.toFinset e t).card
  refine (sum_le_sum (g:=fun X => ν X * ∑ t ∈ C, if Disjoint X.val (S t) then p t else 0)
    fun X _ => mul_le_mul_of_nonneg_left (edgeDamage_le Y pre post e F X free) (dom.nonneg X)).trans ?_
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  have subset : S t ⊆ ER.pairs n := sdiff_subset.trans (inter_subset_left.trans (inside_subset _))
  have dis : Disjoint (S t) F := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  rw [← sum_filter, ← sum_mul]
  have small : (S t).card ≤ b.choose 2 := by
    have h : S t ⊆ inside t.val := sdiff_subset.trans inter_subset_left
    exact (card_le_card h).trans_eq (by rw [inside_size,(mem_powersetCard.mp t.property).2])
  exact (mul_le_mul_of_nonneg_right (dom.absence (S t) subset dis small) (by unfold p; positivity)).trans
    ((mul_comm _ _).le.trans (candidate_cost_le Y pre F he t))

theorem meanDamage_local (Y : Finset (Label n b)) (F : ER.Edges n) (legal : F ⊆ ER.pairs n)
    (ν : Graph n → ℝ) (dom : LocalAbsence b F ν) :
    meanDamage Y F ν ≤ ∑ t, Hazard.prob Y t * ((F ∩ inside t.val).card:ℝ) *
      (2:ℝ)^(F ∩ inside t.val).card := by
  let todo := (ER.pairs n \ Zigzag.holes Y).toList
  unfold meanDamage
  refine (sum_le_sum (g:=fun e => ∑ t ∈ (univ : Finset (Label n b)).filter
      (fun t => e ∈ inside t.val), Hazard.prob Y t * (2:ℝ)^(F ∩ inside t.val).card)
    fun e he => ?_).trans ?_
  · have seen : e ∈ todo := mem_toList.mpr
      (mem_sdiff.mpr ⟨legal (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩)
    obtain ⟨pre,post,eq⟩ := List.append_of_mem seen
    have free : FreeEdges Y todo ∅ (Zigzag.holes Y) := initial_free Y
    change (∑ X, ν X * edgeDamage Y todo e X) ≤ _
    rw [eq] at free ⊢
    exact mean_edgeDamage_le Y pre post e F (mem_sdiff.mp he).1 free ν dom
  · simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun t _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have sub : (F \ Zigzag.holes Y).filter (fun e => e ∈ inside t.val) ⊆ F ∩ inside t.val :=
      fun e he => mem_inter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩
    calc
      _ ≤ ((F ∩ inside t.val).card:ℝ) * (Hazard.prob Y t * (2:ℝ)^(F ∩ inside t.val).card) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) (by unfold Hazard.prob; positivity)
      _ = _ := by ring

theorem meanDamage_local_placement (Y : Finset (Label n b)) (V : Block n) (P : Finset (Block n))
    (ν : Equiv.Perm V → Graph n → ℝ)
    (dom : ∀ σ, LocalAbsence b (internal (rename σ.symm P)) (ν σ)) :
    (∑ σ, meanDamage Y (internal (rename σ.symm P)) (ν σ)) / V.card.factorial ≤
      damageEnvelope Y V P := by
  unfold damageEnvelope
  refine (div_le_div_of_nonneg_right (sum_le_sum (g:=fun σ => ∑ t, Hazard.prob Y t *
      (internalCount t.val P σ:ℝ) * (2:ℝ)^internalCount t.val P σ) fun σ _ => ?_)
      (by positivity)).trans_eq ?_
  · refine meanDamage_local Y _ (fun e he => ?_) _ (dom σ)
    obtain ⟨D,_,hD⟩ := mem_biUnion.mp he
    exact inside_subset _ hD
  · rw [sum_comm, sum_div]
    apply sum_congr rfl
    intro t _
    simp only [mul_assoc, ← mul_sum, mul_div_assoc]

#print axioms meanDamage_local_placement
end CountGate

end Response.Zigzag.Replica.FibreRepair

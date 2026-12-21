module

public import ZigzagOddsHarris
@[expose] public section

/-! Restoration of omitted tags under a signed edge field. The relative
loss is bounded by the tilted active mean of the omitted tags. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n : ℕ} {I : Type*}

private def graphLift (f : Graph n → ℝ) (S : ER.Edges n) : ℝ :=
  if h : S ∈ (ER.pairs n).powerset then f ⟨S,h⟩ else 0

private theorem fieldOdds (R : ER.Edges n) (θ : Fin n × Fin n → ℝ) (f : Graph n → ℝ) :
    (∑ G, fieldTerm R θ G*f G) = oddsSum (ER.pairs n \ R) (fun e => exp (θ e)) (graphLift f) := by
  have sets : ((ER.pairs n).powerset.filter fun S => Disjoint S R) = (ER.pairs n \ R).powerset := by
    ext S
    simp only [mem_filter,mem_powerset,subset_sdiff]
  unfold fieldTerm Zigzag.miss oddsSum
  simp only [ite_mul,one_mul,zero_mul,exp_sum]
  have eq (G : Graph n) : graphLift f G.val = f G := dite_eq_left G.property
  simp_rw [← eq]
  rw [graph_sum (fun S : ER.Edges n => if Disjoint S R then
    (∏ e ∈ S, exp (θ e))*graphLift f S else 0), ← sum_filter, sets]

theorem field_harris_opposite (R : ER.Edges n) (θ : Fin n × Fin n → ℝ) (f g : Graph n → ℝ)
    (hf : ∀ G H, G.val ⊆ H.val → f G ≤ f H) (hg : ∀ G H, G.val ⊆ H.val → g H ≤ g G) :
    (∑ G, fieldTerm R θ G) * (∑ G, fieldTerm R θ G*(f G*g G)) ≤
      (∑ G, fieldTerm R θ G*f G) * (∑ G, fieldTerm R θ G*g G) := by
  have valid (S : ER.Edges n) (hs : S ⊆ ER.pairs n \ R) : S ∈ (ER.pairs n).powerset :=
    mem_powerset.mpr (hs.trans sdiff_subset)
  have lift (f : Graph n → ℝ) (S : ER.Edges n) (hs : S ⊆ ER.pairs n \ R) : graphLift f S = f ⟨S,valid S hs⟩ :=
    dite_eq_left (valid S hs)
  have h := odds_harris_opposite (ER.pairs n \ R) (fun e => exp (θ e)) (graphLift f) (graphLift g)
    (fun e => (exp_pos _).le)
    (fun S T sub hT => by rw [lift _ _ hT, lift _ _ (sub.trans hT)]; exact hf _ _ sub)
    (fun S T sub hT => by rw [lift _ _ hT, lift _ _ (sub.trans hT)]; exact hg _ _ sub)
  have one : oddsSum (ER.pairs n \ R) (fun e => exp (θ e)) (fun _ => 1) =
      oddsSum (ER.pairs n \ R) (fun e => exp (θ e)) (graphLift (fun _ => 1)) := by
    unfold oddsSum
    exact sum_congr rfl fun S hS => by rw [lift _ _ (mem_powerset.mp hS)]
  have both : oddsSum (ER.pairs n \ R) (fun e => exp (θ e)) (fun S => graphLift f S*graphLift g S) =
      oddsSum (ER.pairs n \ R) (fun e => exp (θ e)) (graphLift (fun G => f G*g G)) := by
    unfold oddsSum
    exact sum_congr rfl fun S hS => by simp only [lift _ _ (mem_powerset.mp hS)]
  rw [one,both,← fieldOdds,← fieldOdds,← fieldOdds,← fieldOdds] at h
  simpa only [mul_one] using h

theorem tagged_field_absence (R S : ER.Edges n) (θ : Fin n × Fin n → ℝ) (T : Finset I)
    (E : I → ER.Edges n) (γ : I → ℝ) (nonneg : ∀ i, 0 ≤ γ i) (legal : S ⊆ ER.pairs n) :
    (∑ G, fieldTerm (R ∪ S) θ G*tagPenalty T E γ G) ≤
      (∏ e ∈ S \ R, (1+exp (θ e))⁻¹) * ∑ G, fieldTerm R θ G*tagPenalty T E γ G := by
  have h := field_harris_opposite R θ (tagPenalty T E γ) (Zigzag.miss S)
    (fun _ _ h => tagPenalty_monotone T E γ nonneg h) (fun G H sub => by
      unfold Zigzag.miss
      by_cases d : Disjoint H.val S
      · rw [ite_eq_left d,ite_eq_left (d.mono_left sub)]
      · rw [ite_eq_right d]; split <;> norm_num)
  have term (G : Graph n) : fieldTerm R θ G * (tagPenalty T E γ G * Zigzag.miss S G) =
      fieldTerm (R ∪ S) θ G * tagPenalty T E γ G := by
    unfold fieldTerm
    rw [← miss_union]
    ring
  have bare (G : Graph n) : fieldTerm R θ G * Zigzag.miss S G = fieldTerm (R ∪ S) θ G := by
    unfold fieldTerm
    rw [← miss_union]
    ring
  simp only [term,bare,fieldTerm_sum] at h
  have pos : 0 < fieldNormaliser R θ := prod_pos fun e _ => by positivity
  rw [← field_normaliser_tag_ratio R S θ legal, div_mul_eq_mul_div]
  exact (le_div_iff₀ pos).mpr (by simpa only [mul_comm] using h)

private theorem prod_loss_le {A : Finset I} {w : I → ℝ} (nn : ∀ i, 0 ≤ w i)
    (le_one : ∀ i, w i ≤ 1) : 1 - (∏ i ∈ A, (1-w i)) ≤ ∑ i ∈ A, w i := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have h : (∏ i ∈ A, (1-w i)) ≤ 1 :=
      prod_le_one₀ (fun i _ => sub_nonneg.mpr (le_one i)) (fun i _ => by linarith [nn i])
    nlinarith only [ih,mul_le_mul_of_nonneg_left h (nn i)]

theorem tagged_field_restore (R : ER.Edges n) (θ : Fin n × Fin n → ℝ) (A B : Finset I)
    (dis : Disjoint A B) (E : I → ER.Edges n) (γ : I → ℝ) (nonneg : ∀ i, 0 ≤ γ i)
    (legal : ∀ i, E i ⊆ ER.pairs n) :
    (∑ G, fieldTerm R θ G*tagPenalty A E γ G) -
      (∑ G, fieldTerm R θ G*tagPenalty (A ∪ B) E γ G) ≤
      (∑ i ∈ B, (1-exp (-γ i)) * ∏ e ∈ E i \ R, (1+exp (θ e))⁻¹) *
        ∑ G, fieldTerm R θ G*tagPenalty A E γ G := by
  let w (G : Graph n) := fieldTerm R θ G*tagPenalty A E γ G
  let z (i : I) := 1-exp (-γ i)
  have hz (i : I) : 0 ≤ z i := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (nonneg i)))
  have split (G : Graph n) : tagPenalty (A ∪ B) E γ G = tagPenalty A E γ G*tagPenalty B E γ G := by
    simp only [tagPenalty,sum_union dis,neg_add,exp_add]
  have weight (G : Graph n) : 0 ≤ w G := by
    refine mul_nonneg ?_ (exp_pos _).le
    unfold fieldTerm Zigzag.miss
    split <;> positivity
  have step (G : Graph n) : 1-tagPenalty B E γ G ≤ ∑ i ∈ B, z i*Zigzag.miss (E i) G := by
    rw [tagPenalty_product]
    have h (i : I) : 1+(exp (-γ i)-1)*Zigzag.miss (E i) G = 1-z i*Zigzag.miss (E i) G := by
      unfold z
      ring
    simp_rw [h]
    apply prod_loss_le
    · intro i
      unfold Zigzag.miss
      split
      · simpa only [mul_one] using hz i
      · rw [mul_zero]
    · intro i
      unfold Zigzag.miss
      split
      · rw [mul_one]; unfold z; linarith [exp_pos (-γ i)]
      · norm_num
  have union (G : Graph n) (i : I) : w G*Zigzag.miss (E i) G = fieldTerm (R ∪ E i) θ G*tagPenalty A E γ G := by
    unfold w fieldTerm
    rw [← miss_union]
    ring
  simp_rw [split, ← mul_assoc]
  change (∑ G, w G) - (∑ G, w G * tagPenalty B E γ G) ≤
    (∑ i ∈ B, z i * ∏ e ∈ E i \ R, (1+exp (θ e))⁻¹) * ∑ G, w G
  rw [← sum_sub_distrib]
  simp_rw [← mul_one_sub]
  refine (sum_le_sum (g:=fun G => w G * ∑ i ∈ B, z i * Zigzag.miss (E i) G)
    fun G _ => mul_le_mul_of_nonneg_left (step G) (weight G)).trans ?_
  calc
    _ = ∑ i ∈ B, z i * ∑ G, fieldTerm (R ∪ E i) θ G*tagPenalty A E γ G := by
      simp_rw [mul_sum, ← mul_left_comm (z _) (w _), union]
      rw [sum_comm]
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (tagged_field_absence R (E i) θ A E γ nonneg (legal i)) (hz i)

end Response.Zigzag.Replica.FibreRepair

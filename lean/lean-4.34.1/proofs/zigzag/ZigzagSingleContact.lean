module

public import ZigzagRetainedPair
@[expose] public section

/-! The covariance when two actual retained labels share a single free
edge. Its fair leading term has a uniform signed-field error. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

theorem tiltedAbsence_union_inter (R S T : ER.Edges n) (θ : EdgeField n)
    (hs : S ⊆ ER.pairs n) (ht : T ⊆ ER.pairs n) :
    tiltedAbsence R (S ∪ T) θ * tiltedAbsence R (S ∩ T) θ =
      tiltedAbsence R S θ * tiltedAbsence R T θ := by
  have hi : (S ∩ T) \ R = (S \ R) ∩ (T \ R) := by
    ext e
    simp only [mem_sdiff,mem_inter]
    tauto
  unfold tiltedAbsence
  rw [field_normaliser_tag_ratio _ _ _ (union_subset hs ht),
    field_normaliser_tag_ratio _ _ _ (inter_subset_left.trans hs),field_normaliser_tag_ratio _ _ _ hs,
    field_normaliser_tag_ratio _ _ _ ht,union_sdiff_distrib,hi]
  exact prod_union_inter

def taggedCovariance (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) (s t : Label n b) : ℝ :=
  taggedPair R θ z s t-taggedMarginal R θ z s*taggedMarginal R θ z t

theorem taggedCovariance_single (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (s t : Label n b) (e : Fin n × Fin n)
    (shared : (inside s.val ∩ inside t.val) \ R = {e}) :
    taggedCovariance R θ z s t = exp (θ e)*taggedMarginal R θ z s*taggedMarginal R θ z t := by
  have h := tiltedAbsence_union_inter R (inside s.val) (inside t.val) θ (inside_subset _) (inside_subset _)
  have its : tiltedAbsence R (inside s.val ∩ inside t.val) θ = (1+exp (θ e))⁻¹ := by
    rw [tiltedAbsence,field_normaliser_tag_ratio _ _ _ (inter_subset_left.trans (inside_subset _)),shared,prod_singleton]
  rw [its,← div_eq_mul_inv] at h
  have j := (div_eq_iff (by positivity : 1+exp (θ e) ≠ 0)).mp h
  unfold taggedCovariance taggedPair taggedMarginal
  rw [j]
  ring

theorem taggedCovariance_disjoint (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (s t : Label n b) (shared : (inside s.val ∩ inside t.val) \ R = ∅) :
    taggedCovariance R θ z s t = 0 := by
  have h := tiltedAbsence_union_inter R (inside s.val) (inside t.val) θ (inside_subset _) (inside_subset _)
  have its : tiltedAbsence R (inside s.val ∩ inside t.val) θ = 1 := by
    rw [tiltedAbsence,field_normaliser_tag_ratio _ _ _ (inter_subset_left.trans (inside_subset _)),shared,prod_empty]
  rw [its,mul_one] at h
  unfold taggedCovariance taggedPair taggedMarginal
  rw [h]
  ring

theorem tiltedAbsence_ge (R S : ER.Edges n) (θ : EdgeField n) {η : ℝ}
    (legal : S ⊆ ER.pairs n) (field : ∀ e ∈ S, |θ e| ≤ η) :
    exp (-η*((S \ R).card:ℝ))/(2:ℝ)^(S \ R).card ≤ tiltedAbsence R S θ := by
  have one (e : Fin n × Fin n) (he : e ∈ S \ R) : exp (-η)/2 ≤ (1+exp (θ e))⁻¹ := by
    have h := field e (mem_sdiff.mp he).1
    have hη : 0 ≤ η := (abs_nonneg _).trans h
    rw [← one_div,div_le_div_iff₀ (by norm_num) (by positivity),mul_add,mul_one,← exp_add]
    have a := exp_le_one_iff.mpr (neg_nonpos.mpr hη)
    have c := exp_le_one_iff.mpr (by linarith [(abs_le.mp h).2] : -η+θ e ≤ 0)
    linarith
  unfold tiltedAbsence
  rw [field_normaliser_tag_ratio R S θ legal]
  calc
    _ = ∏ _e ∈ S \ R, exp (-η)/2 := by rw [prod_const,div_pow,← exp_natCast_mul,mul_comm]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) one

def fairTagged (z : Label n b → ℝ) (s : Label n b) : ℝ := z s/(2:ℝ)^(b.choose 2)

theorem singleContact_covariance_error (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {η : ℝ} (hη : 0 ≤ η) (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η)
    (s t : Label n b) (e : Fin n × Fin n) (rs : Disjoint (inside s.val) R) (rt : Disjoint (inside t.val) R)
    (shared : (inside s.val ∩ inside t.val) \ R = {e}) :
    |taggedCovariance R θ z s t-fairTagged z s*fairTagged z t| ≤
      fairTagged z s*fairTagged z t*(exp (η*(2*b.choose 2+1))-1) := by
  let Q := b.choose 2
  let p := fairTagged z s*fairTagged z t
  let B := η*(2*(Q:ℝ)+1)
  have bn : 0 ≤ B := by unfold B; positivity
  have pn : 0 ≤ p := by unfold p fairTagged; positivity [nn s,nn t]
  have step (u : Label n b) (r : Disjoint (inside u.val) R) :
      exp (-η*Q)*fairTagged z u ≤ taggedMarginal R θ z u ∧
        taggedMarginal R θ z u ≤ exp (η*Q)*fairTagged z u := by
    have card : (inside u.val).card = Q := by rw [inside_size,(mem_powersetCard.mp u.property).2]
    have low := tiltedAbsence_ge R (inside u.val) θ (inside_subset _)
      (fun a ha => field a (inside_subset _ ha))
    rw [sdiff_eq_left.mpr r,card] at low
    have up := tiltedAbsence_le_free R (inside u.val) θ hη (inside_subset _)
      (fun a ha => field a (inside_subset _ ha))
    rw [sdiff_eq_left.mpr r,card] at up
    unfold taggedMarginal fairTagged
    constructor
    · calc
        _ = z u*(exp (-η*Q)/(2:ℝ)^Q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left low (nn u)
    · exact (mul_le_mul_of_nonneg_left up (nn u)).trans_eq (by ring)
  have hfree : e ∈ (inside s.val ∩ inside t.val) \ R := by rw [shared]; exact mem_singleton_self _
  have he : e ∈ ER.pairs n := inside_subset _ (mem_inter.mp (mem_sdiff.mp hfree).1).1
  have lo : exp (-η) ≤ exp (θ e) := exp_le_exp.mpr (abs_le.mp (field e he)).1
  have hi : exp (θ e) ≤ exp η := exp_le_exp.mpr (abs_le.mp (field e he)).2
  have ml (u : Label n b) (r : Disjoint (inside u.val) R) : 0 ≤ taggedMarginal R θ z u :=
    (mul_nonneg (exp_pos _).le (by unfold fairTagged; positivity [nn u])).trans (step u r).1
  have low : p*exp (-B) ≤ taggedCovariance R θ z s t := by
    rw [taggedCovariance_single R θ z s t e shared]
    refine (le_of_eq ?_).trans (mul_le_mul (mul_le_mul lo (step s rs).1
      (by unfold fairTagged; positivity [nn s]) (exp_pos _).le) (step t rt).1
      (by unfold fairTagged; positivity [nn t]) (mul_nonneg (exp_pos _).le (ml s rs)))
    rw [show -B = -η+(-η*Q)+(-η*Q) by unfold B; ring,exp_add,exp_add]
    unfold p
    ring
  have high : taggedCovariance R θ z s t ≤ p*exp B := by
    rw [taggedCovariance_single R θ z s t e shared]
    refine (mul_le_mul (mul_le_mul hi (step s rs).2 (ml s rs) (exp_pos _).le) (step t rt).2
      (ml t rt) (by unfold fairTagged; positivity [nn s])).trans_eq ?_
    rw [show B = η+(η*Q)+(η*Q) by unfold B; ring,exp_add,exp_add]
    unfold p
    ring
  change |taggedCovariance R θ z s t - p| ≤ p*(exp B-1)
  rw [abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_left (show 2 ≤ exp B+exp (-B) by linarith [add_one_le_exp B,add_one_le_exp (-B)]) pn
    linarith
  · linarith

end Response.Zigzag.Replica.FibreRepair

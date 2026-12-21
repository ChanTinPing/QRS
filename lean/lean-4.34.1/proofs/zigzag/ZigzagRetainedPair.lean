module

public import ZigzagTagPairBound
public import ZigzagTagWeight
@[expose] public section

/-! Uniform comparison of retained private-tag probabilities under a
signed field with their fair-graph pair probabilities. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

abbrev EdgeField (n : ℕ) := Fin n × Fin n → ℝ

def retained (R : ER.Edges n) (s : Label n b) : Prop := (inside s.val ∩ R).card ≤ 1

def tiltedAbsence (R S : ER.Edges n) (θ : EdgeField n) : ℝ :=
  fieldNormaliser (R ∪ S) θ / fieldNormaliser R θ

theorem tiltedAbsence_le_free (R S : ER.Edges n) (θ : EdgeField n) {η : ℝ} (hη : 0 ≤ η)
    (legal : S ⊆ ER.pairs n) (field : ∀ e ∈ S, |θ e| ≤ η) :
    tiltedAbsence R S θ ≤ exp (η*S.card)/(2:ℝ)^(S \ R).card := by
  have one (e : Fin n × Fin n) (he : e ∈ S \ R) : (1+exp (θ e))⁻¹ ≤ exp η/2 := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [mul_add,mul_one,← exp_add]
    have a := exp_le_exp.mpr hη
    have hb : 0 ≤ η+θ e := by linarith [(abs_le.mp (field e (mem_sdiff.mp he).1)).1]
    have b := exp_le_exp.mpr hb
    rw [exp_zero] at a b
    linarith
  unfold tiltedAbsence
  rw [field_normaliser_tag_ratio R S θ legal]
  calc
    _ ≤ ∏ _e ∈ S \ R, exp η/2 := prod_le_prod₀ (fun _ _ => by positivity) one
    _ = exp (η*((S \ R).card:ℝ))/(2:ℝ)^(S \ R).card := by
      rw [prod_const,div_pow,← exp_natCast_mul,mul_comm]
    _ ≤ exp (η*S.card)/(2:ℝ)^(S \ R).card := by
      refine div_le_div_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hη)) (by positivity)
      exact_mod_cast card_le_card (sdiff_subset (s:=S) (t:=R))

theorem tiltedAbsence_le (R S : ER.Edges n) (θ : EdgeField n) {η : ℝ} (hη : 0 ≤ η)
    (legal : S ⊆ ER.pairs n) (field : ∀ e ∈ S, |θ e| ≤ η) :
    tiltedAbsence R S θ ≤ exp (η*S.card)*(2:ℝ)^(S ∩ R).card/(2:ℝ)^S.card := by
  refine (tiltedAbsence_le_free R S θ hη legal field).trans_eq ?_
  rw [← card_sdiff_add_card_inter S R,pow_add]
  field_simp

def taggedPair (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) (s t : Label n b) : ℝ :=
  z s*z t*tiltedAbsence R (inside s.val ∪ inside t.val) θ

theorem taggedPair_le (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {η : ℝ} (hη : 0 ≤ η) (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η)
    {s t : Label n b} (hs : retained R s) (ht : retained R t) :
    taggedPair R θ z s t ≤
      4*exp (η*(2*b.choose 2))*(z s/(2:ℝ)^(b.choose 2))* (z t*neighborMass s t) := by
  let S := inside s.val ∪ inside t.val
  let Q := b.choose 2
  have legal : S ⊆ ER.pairs n := union_subset (inside_subset _) (inside_subset _)
  have sc : (inside s.val).card = Q := by rw [inside_size,(mem_powersetCard.mp s.property).2]
  have tc : (inside t.val).card = Q := by rw [inside_size,(mem_powersetCard.mp t.property).2]
  have intersection : (inside s.val ∩ inside t.val).card = (pairOverlap s t).choose 2 := by
    rw [← inside_inter,inside_size,pairOverlap]
  have exact_card : S.card + (pairOverlap s t).choose 2 = 2*Q := by
    change (inside s.val ∪ inside t.val).card + _ = _
    rw [← intersection,card_union_add_card_inter,sc,tc,two_mul]
  have rcard : (S ∩ R).card ≤ 2 := by
    have h : S ∩ R = (inside s.val ∩ R) ∪ (inside t.val ∩ R) := by
      ext e
      simp only [S,mem_inter,mem_union]
      tauto
    rw [h]
    exact (card_union_le _ _).trans (Nat.add_le_add hs ht)
  have unif : exp (η*S.card)*(2:ℝ)^(S ∩ R).card ≤ 4*exp (η*(2*Q)) := by
    have es : exp (η*S.card) ≤ exp (η*(2*Q)) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show S.card ≤ 2*Q by omega)) hη)
    have c := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) rcard
    simpa only [show (2:ℝ)^2=4 by norm_num,mul_comm _ (4:ℝ)] using
      mul_le_mul es c (by positivity) (by positivity)
  have denom : (2:ℝ)^S.card * (2:ℝ)^((pairOverlap s t).choose 2) = ((2:ℝ)^Q)^2 := by
    rw [← pow_add,exact_card,Nat.mul_comm 2 Q,pow_mul]
  refine (mul_le_mul_of_nonneg_left (tiltedAbsence_le R S θ hη legal (fun e he => field e (legal he)))
    (mul_nonneg (nn s) (nn t))).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right unif (by positivity))
    (mul_nonneg (nn s) (nn t))).trans_eq ?_
  change _ = 4*exp (η*(2*Q))*(z s/(2:ℝ)^Q)*(z t*((2:ℝ)^((pairOverlap s t).choose 2)/(2:ℝ)^Q))
  have f : (2:ℝ)^((pairOverlap s t).choose 2) = ((2:ℝ)^Q)^2/(2:ℝ)^S.card :=
    (eq_div_iff (by positivity : (2:ℝ)^S.card ≠ 0)).mpr ((mul_comm _ _).trans denom)
  rw [f]
  field_simp

theorem taggedPair_sum_le (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {zmax η : ℝ} (zbound : ∀ s, z s ≤ zmax) (hη : 0 ≤ η)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) {cut : ℕ}
    (row : ∀ s : Label n b, ∑ t ∈ overlapNeighbors cut s, neighborMass s t ≤ pairBudget n b cut) :
    ∑ s ∈ (univ : Finset (Label n b)).filter (retained R),
      ∑ t ∈ (overlapNeighbors cut s).filter (retained R), taggedPair R θ z s t ≤
      4*exp (η*(2*b.choose 2))* (expected n b*zmax^2)*pairBudget n b cut := by
  let C := 4*exp (η*(2*b.choose 2))
  let p := (2:ℝ)^(b.choose 2)
  have pb : 0 ≤ pairBudget n b cut := by unfold pairBudget inner tip base Sharp.tail Sharp.ratio expected; positivity
  refine (sum_le_sum (g:=fun s => C * (z s / p) * (zmax*pairBudget n b cut)) (fun s hs => ?_)).trans ?_
  · have hs' := (mem_filter.mp hs).2
    have znn : 0 ≤ zmax := (nn s).trans (zbound s)
    refine (sum_le_sum (g:=fun t => C*(z s/p)*(z t*neighborMass s t)) (fun t ht =>
      taggedPair_le R θ z nn hη field hs' (mem_filter.mp ht).2)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by unfold p C; positivity [nn s])
    calc
      _ ≤ ∑ t ∈ (overlapNeighbors cut s).filter (retained R), zmax*neighborMass s t := sum_le_sum
        fun t _ => mul_le_mul_of_nonneg_right (zbound t) (by unfold neighborMass; positivity)
      _ ≤ ∑ t ∈ overlapNeighbors cut s, zmax*neighborMass s t :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => by unfold neighborMass; positivity)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (row s) znn
  · have each (s : Label n b) : C*(z s/p)*(zmax*pairBudget n b cut) ≤ C*(zmax/p)*(zmax*pairBudget n b cut) := by
      have znn := (nn s).trans (zbound s)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (zbound s) (by unfold p; positivity)) (by unfold C; positivity))
        (mul_nonneg znn pb)
    refine (sum_le_sum fun s _ => each s).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have cd : ((univ : Finset (Label n b)).filter (retained R)).card ≤ n.choose b := by
      rw [← size,← card_univ]
      exact card_le_card (filter_subset _ _)
    have nonneg : 0 ≤ C*(zmax/p)*(zmax*pairBudget n b cut) := by
      have hz : 0 ≤ zmax/p*zmax := by rw [div_mul_eq_mul_div,← sq]; unfold p; positivity
      rw [show C*(zmax/p)*(zmax*pairBudget n b cut) = C*(zmax/p*zmax)*pairBudget n b cut by ring]
      exact mul_nonneg (mul_nonneg (by unfold C; positivity) hz) pb
    have cast : (((univ : Finset (Label n b)).filter (retained R)).card:ℝ) ≤ n.choose b := Nat.cast_le.mpr cd
    refine (mul_le_mul_of_nonneg_right cast nonneg).trans_eq ?_
    unfold expected C p
    ring

def taggedMarginal (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) (s : Label n b) : ℝ :=
  z s * tiltedAbsence R (inside s.val) θ

theorem taggedNeighbors_sum_le (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {zmax η : ℝ} (zbound : ∀ s, z s ≤ zmax) (hη : 0 ≤ η)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) (s : Label n b)
    (row : ∑ t ∈ overlapNeighbors 2 s, neighborMass s t ≤ pairBudget n b 2) :
    ∑ t ∈ (overlapNeighbors 2 s).filter (retained R), taggedMarginal R θ z t ≤
      2*exp (η*b.choose 2)*zmax*pairBudget n b 2 := by
  let C := 2*exp (η*b.choose 2)*zmax
  have znn := (nn s).trans (zbound s)
  have cnn : 0 ≤ C := by unfold C; positivity
  have step (t : Label n b) (ret : retained R t) : taggedMarginal R θ z t ≤ C*neighborMass s t := by
    have a := tiltedAbsence_le R (inside t.val) θ hη (inside_subset _)
      (fun e h => field e (inside_subset _ h))
    rw [inside_size,(mem_powersetCard.mp t.property).2] at a
    have two : (2:ℝ)^(inside t.val ∩ R).card ≤ 2 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ret
    have zt : z t*(exp (η*b.choose 2)*(2:ℝ)^(inside t.val ∩ R).card) ≤ C := by
      convert mul_le_mul (zbound t) (mul_le_mul_of_nonneg_left two (exp_pos _).le)
        (by positivity) znn using 1
      unfold C
      ring
    have ht : (1:ℝ) ≤ (2:ℝ)^((pairOverlap s t).choose 2) := one_le_pow₀ (by norm_num)
    refine (mul_le_mul_of_nonneg_left a (nn t)).trans ?_
    calc
      _ = (z t*(exp (η*b.choose 2)*(2:ℝ)^(inside t.val ∩ R).card))/(2:ℝ)^(b.choose 2) := by
        ring
      _ ≤ C/(2:ℝ)^(b.choose 2) := div_le_div_of_nonneg_right zt (by positivity)
      _ ≤ _ := by
        unfold neighborMass
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right cnn ht) (by positivity)
  refine (sum_le_sum (g:=fun t => C*neighborMass s t) fun t ht => step t (mem_filter.mp ht).2).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun t _ _ => by unfold neighborMass; positivity)).trans row) cnn

/-- Uniform rarity of the retained neighbor row and of two retained
tags sharing at least three vertices in the sparse phase. -/
theorem retainedPair_window {u b : ℕ → ℕ} {a p : ℝ} (h : Peak u b a) {zmax : ℕ → ℝ}
    (hz : OrderAt u zmax p) (pneg : p < 0) (phase : a+p < 6/5) (close : a+2*p < 1)
    {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (R : ER.Edges (u i)) (θ : EdgeField (u i)) (z : Label (u i) (b i) → ℝ)
      (η : ℝ), 0 ≤ η → η*(2*(b i).choose 2) ≤ 1 → (∀ e ∈ ER.pairs (u i), |θ e| ≤ η) →
      (∀ s, 0 ≤ z s ∧ z s ≤ zmax i) →
        (∀ s, (∑ t ∈ (overlapNeighbors 2 s).filter (retained R), taggedMarginal R θ z t) ≤ ε) ∧
        (∑ s ∈ (univ : Finset (Label (u i) (b i))).filter (retained R),
          ∑ t ∈ (overlapNeighbors 3 s).filter (retained R), taggedPair R θ z s t) ≤ ε := by
  have row_budget := ((OrderAt.fixed h.large (show 0 < 2*exp 1 by positivity)).mul hz).mul
    (pairBudget_order (cut:=2) h)
  have pair_budget := ((OrderAt.fixed h.large (show 0 < 4*exp 1 by positivity)).mul
    (h.amount.mul (hz.nat 2))).mul (pairBudget_order (cut:=3) h)
  have row_small := row_budget.zero h.large (by
    norm_num
    rw [add_max, max_lt_iff]
    constructor <;> linarith)
  have pair_small := pair_budget.zero h.large (by
    norm_num
    rw [add_max, max_lt_iff]
    constructor <;> linarith)
  filter_upwards [neighborMass_window h,hz.pos,row_small.eventually (gt_mem_nhds positive),
    pair_small.eventually (gt_mem_nhds positive)] with i rows zpos rb pb R θ z η hη ηbound field nn
  have ηnn : 0 ≤ η*((b i).choose 2:ℝ) := mul_nonneg hη (Nat.cast_nonneg _)
  have en : exp (η*(b i).choose 2) ≤ exp 1 := exp_le_exp.mpr (by nlinarith only [ηbound,ηnn])
  have ep : exp (η*(2*(b i).choose 2)) ≤ exp 1 := exp_le_exp.mpr ηbound
  have bn (cut : ℕ) : 0 ≤ pairBudget (u i) (b i) cut := by
    unfold pairBudget inner tip base Sharp.tail Sharp.ratio expected
    positivity
  constructor
  · intro s
    refine (taggedNeighbors_sum_le R θ z (fun t => (nn t).1) (fun t => (nn t).2) hη field s (rows 2 s)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left en (by norm_num)) zpos.le) (bn 2)).trans rb.le
  · refine (taggedPair_sum_le R θ z (fun t => (nn t).1) (fun t => (nn t).2) hη field (rows 3)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ep (by norm_num)) (by unfold expected; positivity)) (bn 3)).trans pb.le

end Response.Zigzag.Replica.FibreRepair

module

public import ZigzagSingleContact
@[expose] public section

/-! Uniform summability of the signed-field error for the two-point
intersections away from forced edges. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

def contactNeighbors (R : ER.Edges n) (s : Label n b) : Finset (Label n b) :=
  (overlapNeighbors 2 s).filter (fun t => pairOverlap s t = 2 ∧ Disjoint (inside t.val) R)

theorem fairContact_sum_le (R : ER.Edges n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {zmax : ℝ} (zbound : ∀ s, z s ≤ zmax) (hmax : 0 ≤ zmax)
    (rows : ∀ s : Label n b, ∑ t ∈ overlapNeighbors 2 s, neighborMass s t ≤ pairBudget n b 2) :
    (∑ s ∈ (univ : Finset (Label n b)).filter (fun s => Disjoint (inside s.val) R),
      ∑ t ∈ contactNeighbors R s, fairTagged z s*fairTagged z t) ≤
      expected n b*zmax^2*pairBudget n b 2 := by
  let q := (2:ℝ)^(b.choose 2)
  have pb : 0 ≤ pairBudget n b 2 := by unfold pairBudget inner tip base Sharp.tail Sharp.ratio expected; positivity
  have bound (s : Label n b) : ∑ t ∈ contactNeighbors R s, fairTagged z t ≤ zmax*pairBudget n b 2 := by
    refine (sum_le_sum (g:=fun t => zmax*neighborMass s t) fun t _ => ?_).trans ?_
    · unfold fairTagged neighborMass
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (zbound t).trans (le_mul_of_one_le_right hmax (one_le_pow₀ (by norm_num)))
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => by unfold neighborMass; positivity)).trans (rows s)) hmax
  simp_rw [← mul_sum]
  refine (sum_le_sum (g:=fun _ => (zmax/q)*(zmax*pairBudget n b 2)) fun s _ => ?_).trans ?_
  · refine (mul_le_mul_of_nonneg_left (bound s) (by unfold fairTagged; positivity [nn s])).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (zbound s) (by positivity)) (mul_nonneg hmax pb)
  · rw [sum_const,nsmul_eq_mul]
    have count : ((univ : Finset (Label n b)).filter (fun s => Disjoint (inside s.val) R)).card ≤ n.choose b := by
      rw [← size,← card_univ]
      exact card_le_card (filter_subset _ _)
    have cast : (((univ : Finset (Label n b)).filter (fun s => Disjoint (inside s.val) R)).card:ℝ) ≤ n.choose b :=
      Nat.cast_le.mpr count
    refine (mul_le_mul_of_nonneg_right cast (by unfold q; positivity)).trans_eq ?_
    unfold q expected
    ring

def contactError (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) : ℝ :=
  ∑ s ∈ (univ : Finset (Label n b)).filter (fun s => Disjoint (inside s.val) R),
    ∑ t ∈ contactNeighbors R s, |taggedCovariance R θ z s t-fairTagged z s*fairTagged z t|

theorem contactError_le (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {η zmax : ℝ} (hmax : 0 ≤ zmax) (zbound : ∀ s, z s ≤ zmax)
    (hη : 0 ≤ η) (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) (small : η*(2*b.choose 2+1) ≤ 1)
    (rows : ∀ s : Label n b, ∑ t ∈ overlapNeighbors 2 s, neighborMass s t ≤ pairBudget n b 2) :
    contactError R θ z ≤ 2*(η*(2*b.choose 2+1))*(expected n b*zmax^2*pairBudget n b 2) := by
  let B := η*(2*(b.choose 2:ℝ)+1)
  let c := 2*B
  have Bnn : 0 ≤ B := by unfold B; positivity
  have cnn : 0 ≤ c := by unfold c; positivity
  have E : exp B-1 ≤ c := by
    have h := abs_exp_sub_one_le (by simpa only [abs_of_nonneg Bnn] using small : |B| ≤ 1)
    rw [abs_of_nonneg Bnn] at h
    exact (le_abs_self _).trans h
  unfold contactError
  refine (sum_le_sum (g:=fun s => ∑ t ∈ contactNeighbors R s, c*(fairTagged z s*fairTagged z t))
    fun s hs => sum_le_sum fun t ht => ?_).trans ?_
  · have rs := (mem_filter.mp hs).2
    obtain ⟨_,hov,rt⟩ := mem_filter.mp ht
    have card : (inside s.val∩inside t.val).card = 1 := by
      rw [← inside_inter,inside_size,← pairOverlap,hov]
      decide
    obtain ⟨e,he⟩ := card_eq_one.mp card
    have sub : Disjoint (inside s.val∩inside t.val) R := rs.mono_left inter_subset_left
    refine (singleContact_covariance_error R θ z nn hη field s t e rs rt (by rw [sdiff_eq_left.mpr sub,he])).trans ?_
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left E (by unfold fairTagged; positivity [nn s,nn t])
  · simp_rw [← mul_sum]
    have h := fairContact_sum_le R z nn zbound hmax rows
    simp_rw [← mul_sum] at h
    exact mul_le_mul_of_nonneg_left h cnn

theorem contactError_window {u b : ℕ → ℕ} {a p : ℝ} (h : Peak u b a) {zmax fieldmax : ℕ → ℝ}
    (hz : OrderAt u zmax p) (hfield : OrderAt u fieldmax (-1)) (phase : a+p < 6/5) (close : a+2*p < 1)
    {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (R : ER.Edges (u i)) (θ : EdgeField (u i)) (z : Label (u i) (b i) → ℝ),
      (∀ e ∈ ER.pairs (u i), |θ e| ≤ fieldmax i) → (∀ s, 0 ≤ z s ∧ z s ≤ zmax i) → contactError R θ z ≤ ε := by
  have B := (hfield.mul ((h.small.nat 2).add (OrderAt.fixed h.large zero_lt_one) h.large))
  have Bsmall := B.zero h.large (by norm_num)
  have hold := (((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul B).mul (h.amount.mul (hz.nat 2))).mul
    (pairBudget_order (cut:=2) h)
  have rate := hold.zero h.large (by
    norm_num
    rw [add_max,max_lt_iff]
    exact ⟨by linarith,by linarith⟩)
  filter_upwards [neighborMass_window h,hz.pos,hfield.pos,Bsmall.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    rate.eventually (gt_mem_nhds positive)] with i rows zpos fpos small bound R θ z field nn
  have count : (2*(b i).choose 2+1:ℝ) ≤ (b i:ℝ)^2+1 := by
    rw [Nat.cast_choose_two]
    nlinarith only [Nat.cast_nonneg (α:=ℝ) (b i)]
  have hB := mul_le_mul_of_nonneg_left count fpos.le
  refine (contactError_le R θ z (fun t => (nn t).1) zpos.le (fun t => (nn t).2) fpos.le field
    (hB.trans small.le) (rows 2)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num))
    (by unfold pairBudget expected inner tip base Sharp.tail Sharp.ratio; positivity)).trans (by
      simpa only [mul_assoc] using bound.le)

end Response.Zigzag.Replica.FibreRepair

module

public import SpinChain
@[expose] public section

/-!
# One-edge controls for terminal intervals

For a binary observable the odds ratio is exact even if one spin class
has weight zero. We use a centered threshold at zero as the bounded score.
Only the positive mass on each side matters. The two-copy bound at the
end will also give a uniform estimate for atomless laws.
-/

namespace FVTerminal
noncomputable section
open MeasureTheory Real

def rank (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

def cut (x : ℝ) := min 1 (max x 0)

def score (ν : Measure ℝ) (x : ℝ) := rank x - ∫ y, rank y ∂ν

def gap (m : ℝ → ℝ) (x : ℝ) : ℝ := 1 - m x ^ 2

theorem measurable_rank : Measurable rank := by
  unfold rank
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem rank_range (x : ℝ) : 0 ≤ rank x ∧ rank x ≤ 1 := by
  unfold rank
  split <;> norm_num

theorem cut_range (x : ℝ) : 0 ≤ cut x ∧ cut x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem measurable_cut : Measurable cut := by unfold cut; fun_prop

theorem gap_range {m : ℝ → ℝ} (hm : ∀ x, |m x| ≤ 1) (x : ℝ) :
    0 ≤ gap m x ∧ gap m x ≤ 1 := by
  unfold gap
  obtain ⟨h,h'⟩ := abs_le.mp (hm x)
  constructor <;> nlinarith

theorem int_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (c : ℝ) (h : ∀ x, |f x| ≤ c) :
    Integrable f μ :=
  .of_bound hf.aestronglyMeasurable c
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem int_rank : Integrable rank ν :=
  int_bound measurable_rank 1 fun x => by
    rw [abs_of_nonneg (rank_range x).1]
    exact (rank_range x).2

theorem score_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    |score ν x| ≤ 1 := by
  have h₀ : 0 ≤ ∫ y, rank y ∂ν := integral_nonneg fun y => (rank_range y).1
  have h₁ : (∫ y, rank y ∂ν) ≤ 1 := by
    simpa using integral_mono (μ := ν) int_rank (integrable_const (1 : ℝ))
      (fun y => (rank_range y).2)
  unfold score
  obtain ⟨h,h'⟩ := rank_range x
  rw [abs_le]
  constructor <;> linarith

theorem measurable_score (ν : Measure ℝ) : Measurable (score ν) :=
  measurable_rank.sub_const _

theorem score_mean (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∫ x, score ν x ∂ν) = 0 := by
  unfold score
  rw [integral_sub int_rank (integrable_const _)]
  simp

def mass (ν : Measure ℝ) : ℝ :=
  min (∫ x, cut x ∂ν) (∫ x, cut (-x) ∂ν)

private theorem pos_side {f : ℝ → ℝ} (hf : Measurable f) (hi : Integrable f ν)
    (hm : (∫ x, f x ∂ν) = 0) (hv : 0 < ∫ x, (f x)^2 ∂ν) :
    0 < ∫ x, cut (f x) ∂ν := by
  have hnn : 0 ≤ fun x => cut (f x) := fun _ => (cut_range _).1
  have hi' : Integrable (fun x => cut (f x)) ν :=
    int_bound (measurable_cut.comp hf) 1 fun x => by
      rw [abs_of_nonneg (cut_range _).1]
      exact (cut_range _).2
  refine lt_of_le_of_ne (integral_nonneg hnn) (fun he => ?_)
  have h := (integral_eq_zero_iff_of_nonneg hnn hi').mp he.symm
  have hn : 0 ≤ᵐ[ν] -f := by
    filter_upwards [h] with x hx
    change cut (f x) = 0 at hx
    change 0 ≤ -f x
    by_contra! h'
    exact (ne_of_gt (lt_min zero_lt_one (lt_max_of_lt_left (show 0 < f x by linarith)))) hx
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi.neg).mp
    (by change (∫ x, -(f x) ∂ν) = 0; rw [integral_neg, hm, neg_zero])
  have hs : (∫ x, (f x)^2 ∂ν) = 0 := by
    rw [← integral_zero ℝ ℝ (μ := ν)]
    apply integral_congr_ae
    filter_upwards [hz] with x hx
    simp only [Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at hx
    simp [hx]
  exact hv.ne' hs

theorem mass_pos (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) : 0 < mass ν := by
  refine lt_min (pos_side measurable_id hi hm hv) ?_
  exact pos_side (f := fun x => -x) measurable_id.neg hi.neg
    (by rw [integral_neg, hm, neg_zero]) (by simpa only [neg_sq] using hv)

/-- The exact binary tilted law, with no assumption on its bias. -/
def Odds (m : ℝ → ℝ) (θ : ℝ) : Prop :=
  ∀ x y, (1 + m y) * (1 - m x) =
    exp (2 * θ * (y - x)) * ((1 - m y) * (1 + m x))

variable {m : ℝ → ℝ} {θ : ℝ}

theorem jump (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ) (x y : ℝ) :
    θ * (y-x) * ((1 - m y) * (1 + m x)) ≤ m y - m x := by
  have hn := mul_nonneg (sub_nonneg.mpr (abs_le.mp (hm y)).2)
    (show 0 ≤ 1 + m x by linarith [(abs_le.mp (hm x)).1])
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2 * θ * (y-x))) hn
  rw [← ho x y] at h
  linarith

theorem loss_jump (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ) {x y t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hle : t ≤ θ * (y-x)) :
    0 ≤ m y - m x ∧ t * gap m x ≤ 3 * (m y - m x) ∧
      t * gap m y ≤ 3 * (m y - m x) := by
  obtain ⟨hx,hx'⟩ := abs_le.mp (hm x)
  obtain ⟨hy,hy'⟩ := abs_le.mp (hm y)
  have hn := mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ 1 + m x by linarith)
  have hj := (mul_le_mul_of_nonneg_right hle hn).trans (jump hm ho x y)
  have hd := (mul_nonneg ht hn).trans hj
  have htd := mul_le_of_le_one_left hd ht'
  refine ⟨hd, ?_, ?_⟩
  · unfold gap
    linarith [mul_le_mul_of_nonneg_left (show 1 + m x ≤ 2 by linarith) (mul_nonneg ht hd)]
  · unfold gap
    linarith [mul_le_mul_of_nonneg_left (show 1 - m y ≤ 2 by linarith) (mul_nonneg ht hd)]

private def side (x y : ℝ) := if 0 ≤ x then cut (-y) else cut y

private theorem side_mul {u v : ℝ} (ht : 0 ≤ θ) (hu : u ≤ 0) (hv : 0 ≤ v) :
    0 ≤ min 1 θ * cut (v-u) ∧ min 1 θ * cut (v-u) ≤ 1 ∧
    min 1 θ * cut (v-u) ≤ θ * (v-u) := by
  have ht' := le_min zero_le_one ht
  obtain ⟨h,h'⟩ := cut_range (v-u)
  have hh : cut (v-u) ≤ v-u := by
    unfold cut
    rw [max_eq_left (show 0 ≤ v-u by linarith)]
    exact min_le_right _ _
  exact ⟨mul_nonneg ht' h, (mul_le_of_le_one_left h (min_le_left _ _)).trans h',
    mul_le_mul (min_le_right _ _) hh h ht⟩

private theorem side_point (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ) (ht : 0 ≤ θ) (x y : ℝ) :
    min 1 θ * gap m x * side x y ≤ 3 * ((rank x-rank y)*(m x-m y)) := by
  have ht' := le_min zero_le_one ht
  have hx := (gap_range hm x).1
  have hc : Monotone cut := fun _ _ h => min_le_min le_rfl (max_le_max h le_rfl)
  by_cases h : 0 ≤ x
  · by_cases h' : 0 ≤ y
    · simp [rank, h, h', side, cut]
    · obtain ⟨hn,hb,hl⟩ := side_mul ht (not_le.mp h').le h
      have hd := (loss_jump hm ho hn hb hl).2.2
      simp only [side, rank, ite_eq_left h, ite_eq_right h', sub_zero, one_mul]
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hc (show -y ≤ x-y by linarith)) ht') hx).trans hd
  · by_cases h' : 0 ≤ y
    · obtain ⟨hn,hb,hl⟩ := side_mul ht (not_le.mp h).le h'
      have hd := (loss_jump hm ho hn hb hl).2.1
      simp only [side, rank, ite_eq_right h, ite_eq_left h', zero_sub, neg_one_mul, neg_sub]
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hc (show y ≤ y-x by linarith)) ht') hx).trans hd
    · simp [rank, h, h', side, cut, max_eq_right (not_le.mp h').le]

theorem score_control (hf : Measurable m) (hm : ∀ x, |m x| ≤ 1)
    (ho : Odds m θ) (ht : 0 ≤ θ) :
    min 1 θ * mass ν * (∫ x, gap m x ∂ν) ≤ 6 * ∫ x, score ν x * m x ∂ν := by
  have hi := int_bound (μ := ν) hf 1 hm
  have hgap : Integrable (gap m) ν :=
    int_bound (by unfold gap; fun_prop) 1 (fun x => by
      rw [abs_of_nonneg (gap_range hm x).1]
      exact (gap_range hm x).2)
  have hprod : Integrable (fun x => rank x * m x) ν := by
    refine int_bound (measurable_rank.mul hf) 1 fun x => ?_
    rw [abs_mul, abs_of_nonneg (rank_range x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (rank_range x).2).trans (hm x)
  let r := ∫ x, rank x ∂ν
  let a := ∫ x, m x ∂ν
  let b := ∫ x, rank x * m x ∂ν
  have hp (x : ℝ) : min 1 θ * mass ν * gap m x ≤
      3 * (rank x * m x - rank x * a - m x * r + b) := by
    have hs : Integrable (side x) ν ∧ mass ν ≤ ∫ y, side x y ∂ν := by
      unfold side mass
      by_cases h : 0 ≤ x
      · simp only [ite_eq_left h]
        refine ⟨int_bound (measurable_cut.comp measurable_id.neg) 1 (fun y => ?_),
          min_le_right _ _⟩
        rw [abs_of_nonneg (cut_range _).1]
        exact (cut_range _).2
      · simp only [ite_eq_right h]
        refine ⟨int_bound measurable_cut 1 (fun y => ?_), min_le_left _ _⟩
        rw [abs_of_nonneg (cut_range _).1]
        exact (cut_range _).2
    have hr := (int_rank (ν := ν)).const_mul (m x)
    have ha := hi.const_mul (rank x)
    have hk := (integrable_const (μ := ν) (rank x * m x)).sub ha
    have hu := integral_mono (hs.1.const_mul (min 1 θ * gap m x))
      (((hk.sub hr).add hprod).const_mul 3) (fun y => by
        simp only [Pi.sub_apply, Pi.add_apply]
        linarith [side_point hm ho ht x y])
    simp only [Pi.sub_apply, Pi.add_apply] at hu
    erw [integral_const_mul, integral_const_mul, integral_add (hk.sub hr) hprod,
      integral_sub hk hr, integral_sub (integrable_const _) ha, integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hu
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg (le_min zero_le_one ht)
      (gap_range hm x).1)).trans hu
  have hk := hprod.sub (int_rank.mul_const a)
  have hd := hk.sub (hi.mul_const r)
  have hu := integral_mono (hgap.const_mul (min 1 θ * mass ν))
    ((hd.add (integrable_const b)).const_mul 3) hp
  simp only [Pi.sub_apply, Pi.add_apply] at hu
  erw [integral_const_mul, integral_const_mul, integral_add hd (integrable_const b),
    integral_sub hk (hi.mul_const r), integral_sub hprod (int_rank.mul_const a),
    integral_mul_const, integral_mul_const, integral_const, probReal_univ, one_smul] at hu
  unfold score
  simp only [sub_mul]
  rw [integral_sub hprod (hi.const_mul _), integral_const_mul]
  unfold a b r at hu
  linarith

private theorem gap_mul_aux (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ)
    {x y : ℝ} (h : x ≤ y) :
    (1 + θ * |y-x|) * (gap m x * gap m y) ≤ 9 := by
  rw [abs_of_nonneg (sub_nonneg.mpr h), add_mul, one_mul]
  have h₁ := gap_range hm x
  have h₂ := gap_range hm y
  have h₃ := (mul_le_of_le_one_right h₁.1 h₂.2).trans h₁.2
  have hx := abs_le.mp (hm x)
  have hy := abs_le.mp (hm y)
  have hy' : 0 ≤ 1 + m y := by linarith
  have hb := (jump hm ho x y).trans (show m y - m x ≤ 2 by linarith)
  have hc : (1-m x)*(1+m y) ≤ 4 := by
    have := mul_le_mul (show 1 - m x ≤ 2 by linarith) (show 1 + m y ≤ 2 by linarith)
      hy' (by norm_num)
    linarith
  have hd := mul_le_mul hb hc (mul_nonneg (sub_nonneg.mpr hx.2) hy') (by norm_num)
  unfold gap at *
  linarith

theorem gap_pair (hm : ∀ x, |m x| ≤ 1) (ho : Odds m θ) (ht : 0 ≤ θ) (x y : ℝ) :
    gap m x * gap m y ≤ 9 / (1 + θ * |y-x|) := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  rcases le_total x y with h | h
  · exact gap_mul_aux hm ho h
  · rw [abs_sub_comm, mul_comm (gap m x)]
    exact gap_mul_aux hm ho h

end
end FVTerminal

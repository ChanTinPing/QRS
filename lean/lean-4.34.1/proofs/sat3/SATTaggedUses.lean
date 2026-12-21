module

public import SATTaggedOrder
@[expose] public section

/-! The two uses of one-point replacement on actual UnitInterval marks. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Set
open Response.SAT
open Response.ER (UnitInterval Law)

def mass (R : ChannelLaw) : UnitInterval :=
  ⟨highWMoment R 0, highWmass_nonneg R, by
    simp only [highWMoment,pow_zero,mul_one]
    exact (integral_mono (compact_int (by fun_prop)) (integrable_const (1:ℝ))
      (fun x : Input => x.2.property.2)).trans_eq (by simp)⟩

theorem price_direct (P : ChannelLaw) (h : 0 < highWMoment P 0) :
    Prices P (fun x => x.2.val) (mass P) (highTiltScalar P h) := by
  intro g hg
  rw [highTilt_test P h hg.measurable]
  exact mul_div_cancel₀ _ h.ne'

def weight (j : ℕ) (x : Input) := x.2.val * (1-(1-x.2.val)^j)

theorem price_thin (j : ℕ) (P : ChannelLaw) (h : 0 < highWMoment (highRetainedMark j P) 0) :
    Prices P (weight j) (mass (highRetainedMark j P)) (highTiltScalar _ h) := by
  intro g hg
  rw [price_direct _ h _ hg]
  change (∫ u : Input, u.2.val * g u.1 ∂P.toMeasure.map (highNoBlue ∘ highBlueLift j)) = _
  rw [integral_map (highNoBlue_meas.comp (highBlueLift_meas j)).aemeasurable
    (show Continuous (fun u : Input => u.2.val * g u.1) by fun_prop).aestronglyMeasurable]
  rfl

def left (j : ℕ) (x : UnitInterval) := x.val * (1-(1-x.val)^j)

theorem left_thin (j : ℕ) (A : UnitInterval) (u : Input) :
    left j (mult A u.2) ≤ weight j u * left j A := by
  have hi (x : UnitInterval) : 1-x.val ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.2 x.property.2, sub_le_self _ x.property.1⟩
  have h := highBlue_two (hi u.2) (hi A) j
  rw [show 1-u.2.val+(1-(1-u.2.val))*(1-A.val) = 1-A.val*u.2.val by ring] at h
  have ha := mul_le_mul_of_nonneg_left h (mul_nonneg A.property.1 u.2.property.1)
  simp only [left,weight,mult]
  linarith only [ha]

theorem left_comparison (j : ℕ) (P : ChannelLaw)
    (h : 0 < highWMoment (highRetainedMark j P) 0) {d : ℝ} (hd : 0 ≤ d)
    {g : UnitInterval → ℝ} (hg : Continuous g) (hdg : Antitone g) :
    (∫ x, paint (left j) g x ∂(highWeightedPoisson d P).toMeasure) ≤
      (∫ x, left j x.2 ∂(highWeightedPoisson d P).toMeasure) *
      (∫ u, g u ∂(highProductPoisson (d*highWMoment (highRetainedMark j P) 0)
        (highTiltScalar _ h)).toMeasure) := by
  refine joint_le (by unfold weight; fun_prop) (price_thin j P h) hd
    (by unfold left; fun_prop) hg ?_
  intro A a u
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (left_thin j A u))
    (sub_nonneg.2 (hdg (mul_le_of_le_one_right a.property.1 u.1.property.2)))

private theorem gap {u v : ℝ} (hv : 0 ≤ v) (hl : v ≤ u) (hu : u ≤ 1) (j : ℕ) :
    (j:ℝ) * v^j * (u-v) ≤ u^j-v^j := by
  have h0 := sub_nonneg.mpr hl
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (hv.trans hl)
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) j)
      (pow_nonneg hv j)) h0) h0
    have h3 := mul_nonneg (mul_nonneg (pow_nonneg hv j) h0)
      (sub_nonneg.mpr (hl.trans hu))
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith only [h1,h2,h3]

def stepDiff (j : ℕ) (z : ℝ) := ((j:ℝ)+1)*z^j - (j:ℝ)*z^(j+1)

theorem stepDiff_mono {u v : ℝ} (hv : 0 ≤ v) (hl : v ≤ u) (hu : u ≤ 1) (j : ℕ) :
    stepDiff j v ≤ stepDiff j u := by
  have h := gap hv hl hu j
  have h' := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sub_nonneg.2 hu))
    (sub_nonneg.2 (pow_le_pow_left₀ hv hl j))
  unfold stepDiff
  rw [pow_succ,pow_succ]
  linarith only [h,h']

def weighted (F : ℝ → ℝ) (a : UnitInterval) := a.val * F (1-a.val)

theorem associated (P : ChannelLaw) (h : 0 < highWMoment P 0)
    {d : ℝ} (hd : 0 ≤ d) {F : ℝ → ℝ} (hf : Continuous F)
    (hmono : ∀ {u v : ℝ}, 0 ≤ v → v ≤ u → u ≤ 1 → F v ≤ F u)
    {g : UnitInterval → ℝ} (hg : Continuous g) (hdg : Antitone g) :
    (∫ x, weighted F x.2 ∂(highWeightedPoisson d P).toMeasure) *
      (∫ u, g u ∂(highProductPoisson (d*highWMoment P 0) (highTiltScalar _ h)).toMeasure) ≤
      ∫ x, paint (weighted F) g x ∂(highWeightedPoisson d P).toMeasure := by
  let f := fun x => -weighted F x
  have hc : Continuous f := by unfold f weighted; fun_prop
  have hs (A a : UnitInterval) (u : Input) :
      (f (mult A u.2) - u.2.val * f A) * (g (mult a u.1) - g a) ≤ 0 := by
    have hh := hmono (sub_nonneg.mpr A.property.2)
      (sub_le_sub_left (mul_le_of_le_one_right A.property.1 u.2.property.2) 1)
      (sub_le_self _ (mul_nonneg A.property.1 u.2.property.1))
    apply mul_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.2 (hdg
      (mul_le_of_le_one_right a.property.1 u.1.property.2)))
    simp only [f, weighted, mult]
    linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg A.property.1 u.2.property.1)]
  have ht := joint_le (by fun_prop) (price_direct P h) hd hc hg hs
  simp only [paint,f,neg_mul,integral_neg,mass,neg_le_neg_iff] at ht
  exact ht

#print axioms associated
#print axioms left_comparison
end Response.SATSign.Tagged

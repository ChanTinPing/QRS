module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Localization and the scale sum

The random fields enter through a signed first moment at the lower
parameter and a mean fluctuation bound at the higher parameter.
All integrals in a conditional step refer to a fixed background.
The mean positive fluctuation is half the mean absolute fluctuation.
-/

open MeasureTheory Real

namespace Localization

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `eq:local` before taking expectation in the background field. -/
theorem conditional {f g : Ω → ℝ} {u v : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ x, f x ≤ g x)
    (hu : 0 ≤ u) (hs : (∫ x, f x ∂μ) ≤ u)
    (hv : (∫ x, |g x - ∫ y, g y ∂μ| ∂μ) ≤ 2*v) :
    (∫ x, max (g x) 0 ∂μ) ≤ (∫ x, g x ∂μ) - (∫ x, f x ∂μ) + u + v := by
  let m := ∫ x, g x ∂μ
  have h1 : max m 0 ≤ m - (∫ x, f x ∂μ) + u := by
    have h : (∫ x, f x ∂μ) ≤ m := integral_mono hf hg hfg
    exact max_le (by linarith) (by linarith)
  have hi : Integrable (fun x => |g x - m|) μ := (hg.sub (integrable_const m)).abs
  have hi' : Integrable (fun x => max (g x) 0) μ := hg.sup (integrable_const 0)
  have hpt (x : Ω) : 2 * max (g x) 0 ≤
      2 * max m 0 + (g x - m) + |g x - m| := by
    rcases le_total (g x) 0 with h | h
    · rw [max_eq_right h]
      linarith [le_max_right m (0:ℝ), neg_le_abs (g x - m)]
    · rw [max_eq_left h]
      linarith [le_max_left m (0:ℝ), le_abs_self (g x - m)]
  have hs1 : Integrable (fun x => g x - m) μ := hg.sub (integrable_const m)
  have hs2 : Integrable (fun x => 2 * max m 0 + (g x - m)) μ :=
    (integrable_const _).add hs1
  have hsq := integral_mono (hi'.const_mul 2) (hs2.add hi) hpt
  rw [integral_const_mul, integral_add' hs2 hi] at hsq
  have hz : (∫ x, 2 * max m 0 + (g x - m) ∂μ) = 2 * max m 0 := by
    rw [integral_add (integrable_const _) hs1, integral_sub hg (integrable_const m)]
    simp [m]
  rw [hz] at hsq
  dsimp only [m] at h1 hsq
  linarith

/-- Telescope the increases, with different splittings permitted at each step. -/
theorem average {M : ℕ} (hM : 0 < M) {P e : ℝ} {a : ℕ → ℝ}
    (hr : a M - a 0 ≤ 2)
    (hs : ∀ j < M, P ≤ a (j+1) - a j + e) :
    P ≤ 2 / (M : ℝ) + e := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have h := Finset.sum_le_sum (s := Finset.range M)
    (f := fun _ => P - e) (g := fun j => a (j+1) - a j)
    (fun j hj => sub_le_iff_le_add.mpr (hs j (Finset.mem_range.mp hj)))
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [← sub_le_iff_le_add, le_div_iff₀ hm, mul_comm]
  exact h.trans hr

/-- Soft maximum, without an integrability assumption on the logarithm. -/
theorem soft_max {R A : ℝ} (hR : 0 < R) {q : Ω → ℝ}
    (hq : Integrable (fun x => max (-q x) 0) μ)
    (he : Integrable (fun x => exp (-R * q x)) μ)
    (ha : (∫ x, exp (-R * q x) ∂μ) = exp (R*A)) :
    (∫ x, max (-q x) 0 ∂μ) ≤ max A 0 + 1/R := by
  let B := R * max A 0
  have hb : 0 ≤ B := mul_nonneg hR.le (le_max_right _ _)
  have hba : R * A ≤ B := mul_le_mul_of_nonneg_left (le_max_left _ _) hR.le
  have hpt (x : Ω) :
      R * max (-q x) 0 ≤ B + exp (-1-B) * (1 + exp (-R*q x)) := by
    have hn := add_one_le_exp (R * max (-q x) 0 + (-1-B))
    rw [Real.exp_add] at hn
    have hm : exp (R * max (-q x) 0) ≤ 1 + exp (-R*q x) := by
      rcases le_total (-q x) 0 with h | h
      · rw [max_eq_right h, mul_zero, Real.exp_zero]
        exact le_add_of_nonneg_right (exp_pos _).le
      · rw [max_eq_left h, mul_neg, neg_mul]
        exact le_add_of_nonneg_left zero_le_one
    have hm' := mul_le_mul_of_nonneg_right hm (exp_pos (-1-B)).le
    linarith
  have hi := ((integrable_const (1 : ℝ)).add he).const_mul (exp (-1-B))
  have hz := integral_mono (hq.const_mul R) ((integrable_const B).add hi) hpt
  rw [integral_add' (integrable_const B) hi, integral_const_mul R, integral_const_mul (exp (-1-B)),
    integral_add' (integrable_const (1:ℝ)) he, ha] at hz
  simp only [integral_const, probReal_univ, one_smul] at hz
  have hsmall : exp (-1-B) * (1 + exp (R*A)) ≤ 1 := by
    calc
      _ ≤ exp (-1-B) * (exp B + exp B) := mul_le_mul_of_nonneg_left
        (add_le_add (Real.one_le_exp hb) (exp_le_exp.mpr hba)) (exp_pos _).le
      _ = 2 / exp 1 := by
        rw [mul_add, ← exp_add, sub_add_cancel, Real.exp_neg]
        ring
      _ ≤ 1 := (div_le_iff₀ (exp_pos _)).mpr (by linarith [add_one_le_exp (1 : ℝ)])
  rw [← mul_le_mul_iff_right₀ hR, mul_add, mul_div_cancel₀ _ hR.ne']
  exact hz.trans (add_le_add le_rfl hsmall)

/-- An outer average of the conditional bound. Both fields are sampled
from a fixed space; the background and residual can be scaled afterwards. -/
theorem split {f g : Ω → Ω → ℝ} {u v : ℝ}
    (hf : ∀ y, Integrable (f y) μ) (hg : ∀ y, Integrable (g y) μ)
    (hfg : ∀ y x, f y x ≤ g y x)
    (hu : 0 ≤ u) (hs : ∀ y, (∫ x, f y x ∂μ) ≤ u)
    (hv : ∀ y, (∫ x, |g y x - ∫ z, g y z ∂μ| ∂μ) ≤ 2*v)
    (hi : Integrable (fun y => ∫ x, f y x ∂μ) μ)
    (hj : Integrable (fun y => ∫ x, g y x ∂μ) μ)
    (hk : Integrable (fun y => ∫ x, max (g y x) 0 ∂μ) μ) :
    (∫ y, ∫ x, max (g y x) 0 ∂μ ∂μ)
      ≤ (∫ y, ∫ x, g y x ∂μ ∂μ) - (∫ y, ∫ x, f y x ∂μ ∂μ) + u + v := by
  have hr := ((hj.sub hi).add (integrable_const u)).add (integrable_const v)
  have hz := integral_mono hk hr (fun y => conditional (hf y) (hg y) (hfg y) hu (hs y) (hv y))
  rw [integral_add' ((hj.sub hi).add (integrable_const u)) (integrable_const v),
    integral_add' (hj.sub hi) (integrable_const u), integral_sub' hj hi] at hz
  simpa using hz

/-- A grid of tilts of successive ratio R² costs 16/R per step. -/
theorem step_cost {R : ℝ} (hR : 0 < R) (j : ℕ) :
    12 * R^(2*j+1) / R^(2*j+2) + 4 * R^(2*j+2) / R^(2*(j+1)+1) = 16/R := by
  rw [show 2*(j+1)+1 = 2*j+2+1 by omega, pow_succ R (2*j+2),
    show 2*j+2 = 2*j+1+1 by omega, pow_succ R (2*j+1)]
  field_simp
  ring

/-- For the nontrivial range, the grid is nonempty, the last residual
field fits the total variance and the reciprocal grid size is small. -/
theorem grid {R : ℝ} (hr : 1 < R) (hl : 4 * log R ≤ R) :
    let M := ⌊R/(2*log R)⌋₊
    0 < M ∧ (∀ j < M, R^(2*j+2) ≤ exp R) ∧ 2/(M:ℝ) ≤ 8*log R/R := by
  intro M
  have hp := Real.log_pos hr
  have hR : 0 < R := zero_lt_one.trans hr
  have hd : 0 < 2*log R := by positivity
  have ht : 2 ≤ R/(2*log R) := (le_div_iff₀ hd).mpr (by linarith)
  have hu : (M:ℝ) ≤ R/(2*log R) := Nat.floor_le (by positivity)
  have hl' : R/(2*log R) < (M:ℝ) + 1 := Nat.lt_floor_add_one _
  have hm : (0:ℝ) < M := by linarith
  refine ⟨by exact_mod_cast hm, ?_, ?_⟩
  · intro j hj
    have hj' : (j:ℝ)+1 ≤ M := by exact_mod_cast hj
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_exp]
    push_cast
    nlinarith [(le_div_iff₀ hd).mp hu]
  · have hm' : R/(2*log R) ≤ 2*M := by linarith
    exact (div_le_div_iff₀ hm hR).mpr (by nlinarith [(div_le_iff₀ hd).mp hm'])


/-- The localization bound from `eq:local`, monotonicity and the soft maximum.
Here A is the expectation of the signed expression at a given parameter,
P the expectation of its positive part, and Q the mean negative overlap. -/
theorem localize {A P : ℝ → ℝ} {Q R : ℝ} (hr : 1 < R)
    (hQ : Q ≤ 1) (hsoft : Q ≤ P R + 1/R)
    (hb : ∀ a > 0, |A a| ≤ 1)
    (hm : ∀ a ≥ R, P R ≤ P a)
    (hs : ∀ a b t : ℝ, 0 < a → a < b → 0 < t → t ≤ exp R →
      P b ≤ A b - A a + (12*a/t + 4*t/b)) :
    Q ≤ min 1 ((8*log R + 17)/R) := by
  have hR : 0 < R := zero_lt_one.trans hr
  refine le_min hQ ?_
  by_cases hl : 4 * log R ≤ R
  · let M := ⌊R/(2*log R)⌋₊
    obtain ⟨hM,hlt,hsize⟩ := grid hr hl
    let a (j : ℕ) := R^(2*j+1)
    have ha (j : ℕ) : R ≤ a j :=
      le_self_pow₀ hr.le (by omega)
    have hbound (j : ℕ) := abs_le.mp (hb (a j) (hR.trans_le (ha j)))
    have hstep (j : ℕ) (hj : j < M) :
        P R ≤ A (a (j+1)) - A (a j) + 16/R := by
      have hlt' : a j < a (j+1) :=
        pow_lt_pow_right₀ hr (by omega)
      rw [← step_cost hR j]
      exact (hm _ (ha _)).trans (hs (a j) (a (j+1)) (R^(2*j+2))
        (hR.trans_le (ha j)) hlt' (by positivity) (hlt j hj))
    have hp := average (a := fun j => A (a j)) hM
      (sub_le_iff_le_add.mpr (by linarith [(hbound M).2, (hbound 0).1])) hstep
    calc
      Q ≤ P R + 1/R := hsoft
      _ ≤ 8*log R/R + 16/R + 1/R :=
        add_le_add (hp.trans (add_le_add hsize le_rfl)) le_rfl
      _ = _ := by ring
  · exact hQ.trans ((le_div_iff₀ hR).mpr (by linarith))


/-- Split field representation of a log transform: the signed and positive
moments do not depend on the split. In the Gaussian application,
X t a y x is A_a evaluated at sqrt(v²-t²) y + t x. -/
structure SplitInput (μ : Measure Ω) (R : ℝ) (A P : ℝ → ℝ)
    (X : ℝ → ℝ → Ω → Ω → ℝ) : Prop where
  inner : ∀ t ∈ Set.Ioc 0 (exp R), ∀ a > 0, ∀ y, Integrable (X t a y) μ
  outer : ∀ t ∈ Set.Ioc 0 (exp R), ∀ a > 0, Integrable (fun y => ∫ x, X t a y x ∂μ) μ
  outerPos : ∀ t ∈ Set.Ioc 0 (exp R), ∀ a > 0,
    Integrable (fun y => ∫ x, max (X t a y x) 0 ∂μ) μ
  same : ∀ t ∈ Set.Ioc 0 (exp R), ∀ a > 0, (∫ y, ∫ x, X t a y x ∂μ ∂μ) = A a
  samePos : ∀ t ∈ Set.Ioc 0 (exp R), ∀ a > 0, (∫ y, ∫ x, max (X t a y x) 0 ∂μ ∂μ) = P a
  order : ∀ t ∈ Set.Ioc 0 (exp R), ∀ a b, 0 < a → a < b → ∀ y x, X t a y x ≤ X t b y x
  signed : ∀ t ∈ Set.Ioc 0 (exp R), ∀ a > 0, ∀ y, (∫ x, X t a y x ∂μ) ≤ 12*a/t
  fluctuation : ∀ t ∈ Set.Ioc 0 (exp R), ∀ a > 0, ∀ y,
    (∫ x, |X t a y x - ∫ z, X t a y z ∂μ| ∂μ) ≤ 2*(4*t/a)

/-- Combine the double integral estimate with the grid argument. -/
theorem quantitative {A P : ℝ → ℝ} {Q R : ℝ} {X : ℝ → ℝ → Ω → Ω → ℝ}
    (hr : 1 < R) (h : SplitInput μ R A P X) (hQ : Q ≤ 1)
    (hsoft : Q ≤ P R + 1/R) (hb : ∀ a > 0, |A a| ≤ 1) :
    Q ≤ min 1 ((8*log R + 17)/R) := by
  have hR : 0 < R := zero_lt_one.trans hr
  refine localize hr hQ hsoft hb ?_ ?_
  · intro b hb'
    rcases eq_or_lt_of_le hb' with rfl | hlt
    · exact le_rfl
    have hbt := hR.trans hlt
    have ht : exp R ∈ Set.Ioc 0 (exp R) := ⟨exp_pos _, le_rfl⟩
    rw [← h.samePos _ ht _ hR, ← h.samePos _ ht _ hbt]
    refine integral_mono (h.outerPos _ ht _ hR) (h.outerPos _ ht _ hbt) fun y => ?_
    exact integral_mono ((h.inner _ ht _ hR y).sup (integrable_const 0))
      ((h.inner _ ht _ hbt y).sup (integrable_const 0))
      (fun x => max_le_max (h.order _ ht _ _ hR hlt y x) le_rfl)
  · intro a b t ha hab ht ht'
    have hb' := ha.trans hab
    have hti : t ∈ Set.Ioc 0 (exp R) := ⟨ht,ht'⟩
    have hs := split (h.inner _ hti _ ha) (h.inner _ hti _ hb')
      (h.order _ hti _ _ ha hab) (by positivity) (h.signed _ hti _ ha)
      (h.fluctuation _ hti _ hb') (h.outer _ hti _ ha)
      (h.outer _ hti _ hb') (h.outerPos _ hti _ hb')
    rw [h.samePos _ hti _ hb', h.same _ hti _ ha, h.same _ hti _ hb', add_assoc] at hs
    exact hs

end Localization

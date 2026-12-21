module

public import LocalField
public import Signed
public import TiltFluctuation
@[expose] public section

/-!
# Quantitative positivity for an arbitrary finite prior

We identify both the ordinary and positive-part integrals at every split,
then apply the signed bound and the fluctuation bound to the random
normalized prior left after conditioning on the first Gaussian.
-/

namespace LocalField
open MeasureTheory Real FiniteField GaussianFloor
noncomputable section
variable {U I : Type} [Fintype U] [Fintype I]

def av (v : ℝ) (f : (I → ℝ) → ℝ) : ℝ :=
  ∫ x, f (diag (fun _ => v) x) ∂std I

def twice (v t : ℝ) (f : (I → ℝ) → ℝ) (y x : I → ℝ) : ℝ :=
  f (mix (fun _ => √(v^2-t^2)) (fun _ => t) (y,x))

theorem av_integrable {f : (I → ℝ) → ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (v : ℝ) : Integrable (fun x => f (diag (fun _ => v) x)) (std I) :=
  .of_bound (hm.comp (diag (fun _ => v)).continuous.measurable).aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _)

theorem av_bound {f : (I → ℝ) → ℝ} (hb : ∀ x, |f x| ≤ 1) (v : ℝ) : |av v f| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hb _) |>.trans (by simp)

theorem split_av {f : (I → ℝ) → ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    {v t : ℝ} (hv : 0 < v) (ht : t ∈ Set.Ioc 0 (exp (log v))) :
    (∫ y, ∫ x, twice v t f y x ∂std I ∂std I) = av v f ∧
    Integrable (fun y => ∫ x, twice v t f y x ∂std I) (std I) ∧
    (∀ y, Integrable (twice v t f y) (std I)) := by
  rw [exp_log hv] at ht
  let c := fun _ : I => v
  let a := fun _ : I => √(v^2-t^2)
  let b := fun _ : I => t
  have he (i : I) : c i ^ 2 = a i ^ 2 + b i ^ 2 := by
    dsimp only [c,a,b]
    rw [sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ ht.1.le ht.2 _)), sub_add_cancel]
  have hmix := hm.comp (mix a b).continuous.measurable
  have hi : Integrable (fun z => f (mix a b z)) ((std I).prod (std I)) :=
    .of_bound hmix.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hb _)
  refine ⟨?_, hi.integral_prod_left, fun y => ?_⟩
  · change _ = ∫ x, f (diag c x) ∂std I
    rw [← integral_map (diag c).continuous.measurable.aemeasurable hm.aestronglyMeasurable,
        split_law he, integral_map (mix a b).continuous.measurable.aemeasurable
        hm.aestronglyMeasurable, integral_prod _ hi]
    rfl
  · exact .of_bound (hmix.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _)

variable {p : U → ℝ} {A : U → I → ℝ} {v : ℝ}

omit [Fintype I] in
theorem max_bound {f : (I → ℝ) → ℝ} (hb : ∀ x, |f x| ≤ 1) (x : I → ℝ) :
    |max (f x) 0| ≤ 1 := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (abs_le.mp (hb x)).2 zero_le_one

theorem conditional_moment (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u ≠ 0)
    (A : U → I → ℝ) (v t a : ℝ) (y : I → ℝ) :
    let w := tilt p A 1 (diag (fun _ => √(v^2-t^2)) y)
    twice v t (moment p A a) y =
      fun x => Covariance.free (tilt w A t x) (tilt w A t x) (q A) a / a := by
  funext x
  rw [twice, moment, split_tilt (A := A) (B := A) (v := t)
    (b := fun _ => t) hp hn (fun _ _ => rfl)]

theorem split_input [DecidableEq I] (H : Signed)
    (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u ≠ 0)
    (hA : ∀ u, ∑ i, (A u i)^2 ≤ 1) (hv : 0 < v) :
    Localization.SplitInput (std I) (log v)
      (fun a => av v (moment p A a)) (fun a => av v (fun x => max (moment p A a x) 0))
      (fun t a => twice v t (moment p A a)) := by
  have h1 (t : ℝ) (ht : t ∈ Set.Ioc 0 (exp (log v))) (a : ℝ) (ha : 0 < a) :=
    split_av (moment_measurable p A a) (moment_bound hp hn hA ha) hv ht
  have h2 (t : ℝ) (ht : t ∈ Set.Ioc 0 (exp (log v))) (a : ℝ) (ha : 0 < a) :=
    split_av ((moment_measurable p A a).sup measurable_const)
      (max_bound (moment_bound hp hn hA ha)) hv ht
  refine ⟨fun t ht a ha => (h1 t ht a ha).2.2,
    fun t ht a ha => (h1 t ht a ha).2.1,
    fun t ht a ha => (h2 t ht a ha).2.1,
    fun t ht a ha => (h1 t ht a ha).1,
    fun t ht a ha => (h2 t ht a ha).1,
    fun _ _ _ _ ha hab _ _ => moment_mono hp hn _ _ ha hab.le, ?_, ?_⟩
  · intro t ht a ha y
    rw [conditional_moment hp hn A v t a y, integral_div]
    let z := diag (fun _ => √(v^2-t^2)) y
    refine (div_le_iff₀ ha).mpr ?_
    exact (H _ A (tilt_nonneg hp A z) (tilt_total hp hn A z) hA ht.1 ha.le).trans_eq
      (by ring)
  · intro t ht a ha y
    rw [conditional_moment hp hn A v t a y]
    let z := diag (fun _ => √(v^2-t^2)) y
    exact tilt_fluctuation _ A (tilt_nonneg hp A z) (tilt_total hp hn A z) hA ht.1 ha

theorem quantitative [DecidableEq I] (H : Signed)
    (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u ≠ 0)
    (hA : ∀ u, ∑ i, (A u i)^2 ≤ 1) (hv : 0 < v) :
    av v (cost p A) ≤ Scales.D v := by
  have hQ := av_bound (cost_bound hp hn hA) v
  rw [Scales.D]
  split
  · exact (abs_le.mp hQ).2
  next h =>
    have hr : 1 < log v := by linarith
    have hR : 0 < log v := zero_lt_one.trans hr
    refine Localization.quantitative hr (split_input H hp hn hA hv) (abs_le.mp hQ).2 ?_
      (fun a ha => av_bound (moment_bound hp hn hA ha) v)
    have hi := av_integrable (cost_measurable p A) (cost_bound hp hn hA) v
    have hj := av_integrable ((moment_measurable p A (log v)).sup measurable_const)
      (max_bound (moment_bound hp hn hA hR)) v
    have hk := integral_mono hi (hj.add (integrable_const (1/log v)))
      (fun _ => cost_soft hp hn A hR _)
    simp only [Pi.add_apply] at hk
    rw [integral_add hj (integrable_const _), integral_const, probReal_univ, one_smul] at hk
    exact hk

/-- The signed interpolation estimate and the Gaussian rotation estimate
give the explicit rate for all finite label and coordinate sets. -/
theorem positive : FiniteField.Positive := by
  intro U I _ _ _ p A hp ht hA v hv
  have h := quantitative SignedProof.signed hp (by rw [ht]; exact one_ne_zero) hA hv
  simpa only [av, cost, scaled] using h

end
end LocalField

module

public import Response.SATModel.Moments
public import Response.SATModel.Taps
public import Response.SATSign.InverseBudget
@[expose] public section

/-!
# The half-field test for an actual compound Poisson arm

The law given to "arm" is the survival of a single warning, so the
admissible segments are affine in warning laws, not in scalar inputs.
-/

noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset
open ER (Law UnitInterval)
open SAT (Input independent pushScalar)

def word (P : Law) : ℕ → Law
  | 0 => ⟨Measure.dirac SAT.fullValue, inferInstance⟩
  | k+1 => pushScalar SAT.mult_cont (word P k) P

def arm (d : ℝ) (P : Law) := SAT.poissonMix d (word P)

def warning (P : Law) := pushScalar SAT.avoid_cont P P

theorem arm_warning (P : Law) (d : ℝ) : arm d (warning P) = SAT.armPrior d P := by
  have hw : word (warning P) = SAT.priorBranch P := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => rw [word, SAT.priorBranch, ih]; rfl
  rw [arm,hw,SAT.armPrior]

theorem mult_moment (P Q : Law) (j : ℕ) :
    moment (pushScalar SAT.mult_cont P Q) j = moment P j * moment Q j := by
  have hm : (pushScalar SAT.mult_cont P Q).toMeasure =
      (independent P Q).map (Function.uncurry SAT.mult) := rfl
  have hc : Continuous (fun x : UnitInterval => x.val^j) := continuous_subtypeVal.pow _
  unfold moment
  rw [hm, integral_map SAT.mult_cont.measurable.aemeasurable
    hc.aestronglyMeasurable]
  change (∫ p : Input, (p.1.val*p.2.val)^j ∂P.toMeasure.prod Q.toMeasure) = _
  simp_rw [mul_pow]
  exact integral_prod_mul (μ := P.toMeasure) (ν := Q.toMeasure)
    (fun x : UnitInterval => x.val^j) (fun x : UnitInterval => x.val^j)

theorem word_moment (P : Law) (n j : ℕ) : moment (word P n) j = (moment P j)^n := by
  induction n with
  | zero => simp [word,moment,SAT.fullValue]
  | succ n ih => rw [word,mult_moment,ih,pow_succ]

variable {d d' : ℝ} {P : Law}

theorem arm_moment (hd : 0 ≤ d) (P : Law) (j : ℕ) :
    moment (arm d P) j = exp (d * (moment P j - 1)) := by
  have hs := SAT.poisson_sum d (word P) (SAT.compact_int (continuous_subtypeVal.pow j))
  simp only [max_eq_left hd] at hs
  apply hs.unique
  have ht := (NormedSpace.expSeries_div_hasSum_exp (d * moment P j)).mul_left (exp (-d))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,show -d+d*moment P j=d*(moment P j-1) by ring] at ht
  refine ht.congr_fun fun n => ?_
  change ER.poissonMass d n * moment (word P n) j =
     exp (-d) * ((d*moment P j)^n/(n.factorial : ℝ))
  rw [word_moment,ER.poissonMass,mul_pow]
  ring

theorem arm_add (hd : 0 ≤ d) (hd' : 0 ≤ d') (P : Law) :
    pushScalar SAT.mult_cont (arm d P) (arm d' P) = arm (d+d') P := by
  apply moment_ext
  intro j
  rw [mult_moment,arm_moment hd,arm_moment hd',arm_moment (add_nonneg hd hd'),←exp_add,add_mul]

theorem positive_product {Q : Law} (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val)
    (hq : ∀ᵐ z ∂Q.toMeasure, 0 < z.val) :
    ∀ᵐ z ∂(pushScalar SAT.mult_cont P Q).toMeasure, 0 < z.val := by
  have hm : (pushScalar SAT.mult_cont P Q).toMeasure =
      (independent P Q).map (Function.uncurry SAT.mult) := rfl
  rw [hm, ae_map_iff SAT.mult_cont.measurable.aemeasurable
    (measurableSet_lt measurable_const measurable_subtypeVal)]
  unfold independent
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,
    Measure.quasiMeasurePreserving_snd.ae hq] with u h1 h2
  exact mul_pos h1 h2

theorem arm_pos (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (d : ℝ) :
    ∀ᵐ a ∂(arm d P).toMeasure, 0 < a.val := by
  have hw (n : ℕ) : ∀ᵐ a ∂(word P n).toMeasure, 0 < a.val := by
    induction n with
    | zero => simp [word,SAT.fullValue]
    | succ n ih => rw [word]; exact positive_product ih hp
  unfold arm SAT.poissonMix
  exact Measure.ae_sum_iff.2 (fun n => Measure.ae_smul_measure (hw n) _)

abbrev halfField (d : ℝ) (P : Law) := independent (arm (d/2) P) (arm (d/2) P)

theorem half_pos (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (d : ℝ) :
    ∀ᵐ u ∂halfField d P, Pos u := by
  unfold halfField independent
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (arm_pos hp (d/2)),
      Measure.quasiMeasurePreserving_snd.ae (arm_pos hp (d/2))] with u h1 h2
  exact ⟨h1,h2⟩

theorem half_volume (hd : 0 ≤ d) (P : Law) (j : ℕ) :
    (∫ u, (volume u)^j ∂halfField d P) = exp (d * (moment P j - 1)) := by
  unfold volume halfField independent
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun x : UnitInterval => x.val^j) (fun x : UnitInterval => x.val^j)]
  change moment (arm (d/2) P) j * moment (arm (d/2) P) j = _
  rw [arm_moment (by positivity : 0 ≤ d/2), ← exp_add]
  congr 1
  ring


theorem cheap_exp : exp (-(6.4 * 0.18)) ≤ (0.32:ℝ) ∧
    exp (-(6.4 * 0.287)) ≤ (0.16:ℝ) := by
  constructor
  · rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 6.4 * 0.18 by norm_num) 8
    norm_num [sum_range_succ,Nat.factorial] at h
    linarith only [h]
  · rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 6.4 * 0.287 by norm_num) 10
    norm_num [sum_range_succ,Nat.factorial] at h
    linarith only [h]

/-- For survival law P, the mean hit is 1−m₁ and the loss of a double
survival is 1−m₂. The inequalities are affine in this law. -/
theorem pulse_cut {ι : Type} [Fintype ι] {c : ι → ℝ} {x : ι → Input}
    (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i))
    (hp : ∀ᵐ z ∂P.toMeasure, 0 < z.val) (hd : 6.4 ≤ d)
    (h₁ : moment P 1 ≤ 0.82) (h₂ : moment P 2 ≤ 0.713) :
    (∫ u, ∫ v, cross c x u v ∂halfField d P ∂halfField d P) ≤
      0.16 * energy c x 1 + 0.84 * energy c x 0 + 0.16 * level c x := by
  have hd' : 0 ≤ d := le_trans (by norm_num) hd
  have h1 : (∫ u, volume u ∂halfField d P) ≤ 0.32 := by
    have hh := half_volume hd' P 1
    simp only [pow_one] at hh
    rw [hh]
    refine le_trans (exp_le_exp.mpr ?_) cheap_exp.1
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hd',hd]
  have h2 : (∫ u, (volume u)^2 ∂halfField d P) ≤ 0.16 := by
    rw [half_volume hd']
    refine le_trans (exp_le_exp.mpr ?_) cheap_exp.2
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hd',hd]
  have h := averaged_cut hc hx (half_pos hp d) h1 h2
  linarith only [h]


/-- Specialization to a genuine independent pair of inputs. No fixed-point
or initialization assumption is required here. -/
theorem prior_cut {ι : Type} [Fintype ι] {c : ι → ℝ} {x : ι → Input}
    (hc : ∑ i, c i = 0) (hx : ∀ i, Pos (x i))
    (hp : SAT.Regular P) (hd : 6.4 ≤ d)
    (h₁ : 0.425 ≤ moment P 1) (h₂ : moment P 2 ≤ 0.27) :
    (∫ u, ∫ v, cross c x u v ∂halfField d (warning P) ∂halfField d (warning P)) ≤
      0.16 * energy c x 1 + 0.84 * energy c x 0 + 0.16 * level c x := by
  have hs (j : ℕ) : moment (warning P) j =
      ∑ k ∈ range (j+1), (-1)^k * (j.choose k : ℝ) * (moment P k)^2 := by
    have hm : (warning P).toMeasure =
        (independent P P).map (Function.uncurry SAT.avoid) := rfl
    have hh : Continuous (fun z : UnitInterval => z.val^j) := continuous_subtypeVal.pow _
    rw [moment,hm,integral_map SAT.avoid_cont.measurable.aemeasurable hh.aestronglyMeasurable]
    exact SATSign.pairMoment_formula P j
  have hz : moment P 0 = 1 := by simp [moment]
  have hp1 := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.425 by norm_num) h₁ 2
  apply pulse_cut (P := warning P) hc hx (SATSign.positive_avoid hp) hd
  · rw [hs]
    norm_num [sum_range_succ,hz, Nat.choose]
    linarith only [hp1]
  · rw [hs]
    have hp2 := pow_le_pow_left₀ (moment_mem P 2).1 h₂ 2
    norm_num [sum_range_succ,hz, Nat.choose]
    linarith only [hp1,hp2]

#print axioms prior_cut
#print axioms arm_add
end Response.SATModel.Field

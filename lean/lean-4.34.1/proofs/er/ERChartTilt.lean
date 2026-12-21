module

public import ERChartConditional
@[expose] public section

/-! Push an iid sample of calibrated reports through the exact
tilted output map and take the physical Poisson mixture. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)
open scoped ENNReal

variable {P : ER.Law} {μ : ProbabilityMeasure (T k)}

def degree (μ : ProbabilityMeasure (T k)) (n : ℕ) :=
  ((iid μ n).withDensity fun y => ENNReal.ofReal (ratio hk y)).map (out hk n)

theorem degree_read (μ : ProbabilityMeasure (T k)) (n : ℕ) (f : C(T k,ℝ)) :
    (∫ x, f x ∂degree hk μ n) =
      ∫ y, ratio hk y * f (out hk n y) ∂iid μ n := by
  rw [degree,integral_map_of_stronglyMeasurable (out_measurable hk _)
    f.continuous.stronglyMeasurable,integral_withDensity_eq_integral_toReal_smul
      (ratio_cont hk _).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (ratio_nonneg hk _),smul_eq_mul]

theorem Balanced.degree_prob (h : Balanced P μ) (n : ℕ) :
    IsProbabilityMeasure (degree hk μ n) := by
  have eq := h.scalar hk n (1 : C(UnitInterval,ℝ))
  have : IsProbabilityMeasure (listLaw P n) := by unfold listLaw; infer_instance
  have e := degree_read hk μ n (1 : C(T k,ℝ))
  simp only [_root_.one_apply,mul_one] at eq e
  have m : (degree hk μ n Set.univ).toReal = 1 := by
    simpa [Measure.real] using e.trans eq
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp m⟩

def mixture (d : ℝ) (μ : ProbabilityMeasure (T k)) :=
  Measure.sum fun n => ENNReal.ofReal (poissonMass d n) • degree hk μ n

theorem Balanced.mixture_prob (hd : 0 < d) (h : Balanced P μ) :
    IsProbabilityMeasure (mixture hk d μ) := by
  constructor
  have unit (n : ℕ) : degree hk μ n Set.univ = 1 := (h.degree_prob hk n).measure_univ
  rw [mixture,Measure.sum_apply _ MeasurableSet.univ]
  simp only [_root_.smul_apply,unit,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (mass_nonneg hd.le) (mass_total hd.le).summable,
    (mass_total hd.le).tsum_eq,ENNReal.ofReal_one]

def updated (hd : 0 < d) (h : Balanced P μ) : ProbabilityMeasure (T k) :=
  ⟨mixture hk d μ,h.mixture_prob hk hd⟩

theorem updated_push (hd : 0 < d) (h : Balanced P μ) : Push hk d μ (updated hk hd h) := by
  intro f
  have int : Integrable f (updated hk hd h).toMeasure :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change Integrable f (Measure.sum _) at int
  refine HasSum.tsum_eq ((hasSum_integral_measure int).congr_fun fun n => ?_)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (mass_nonneg hd.le _),
    smul_eq_mul,degree_read]

theorem updated_balanced (hd : 0 < d) (h : Balanced P μ) :
    Balanced (transform hk hd.le P) (updated hk hd h) := by
  have push := updated_push hk hd h
  constructor
  · intro g
    let f : C(T k,ℝ) := ⟨fun t => g t.1,g.continuous.comp continuous_fst⟩
    refine (push f).symm.trans ?_
    exact (HasSum.tsum_eq ((mean_transform hk hd.le P g.continuous).congr_fun fun n =>
      congrArg (poissonMass d n * ·) (h.scalar hk n g)))
  intro g a
  let f : C(T k,ℝ) := ⟨fun t => g t.1 * t.2.val a,
    (g.continuous.comp continuous_fst).mul ((col k).P a).continuous⟩
  have cf : Continuous (fun s : UnitInterval => g s * ((1-s.val)/(k:ℝ))) := by fun_prop
  refine (push f).symm.trans ?_
  exact (HasSum.tsum_eq ((mean_transform hk hd.le P cf).congr_fun fun n =>
    congrArg (poissonMass d n * ·) (h.colour hk n g a)))

theorem optimizer (hd : 0 < d) (hp : transform hk hd.le P = P) (h : Balanced P μ) :
    ∃ ν, Balanced P ν ∧ (∀ τ, Balanced P τ → value hk d τ ≤ value hk d ν) ∧ Push hk d ν ν := by
  obtain ⟨ν,hν,maximal⟩ := maximum hk hd h
  have h' := updated_balanced hk hd hν
  rw [hp] at h'
  have push := updated_push hk hd hν
  rw [stationary hk hd hν h' maximal push] at push
  exact ⟨ν,hν,maximal,push⟩

#print axioms optimizer
end Response.ERLower.Chart

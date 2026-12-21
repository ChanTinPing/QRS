module

public import ERScalarPosterior
@[expose] public section

/-! Push the physical conditional scalar and independent reference
observation to the compact calibrated input law. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology ENNReal
open QRSColour

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

variable (t : Half H.J k → Letters hd hk H)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (hs : Stationary hk H.ν H.U hd H.build)

variable (strict : K.strict)

local instance : IsProbabilityMeasure Γ.val := Γ.property

abbrev Sample := UnitInterval × Posterior (Letters hd hk H)

def singleMeasure (i : H.J) : Measure (Chart.T k) :=
  (((H.U i).toMeasure.prod Γ.val).withDensity
    (fun z => ENNReal.ofReal (slot hd hk H t K i z.1 z.2))).map
    (fun z => view hd hk H t K strict i z.1 z.2)

def readTest (i : H.J) (f : C(Chart.T k,ℝ)) (s : UnitInterval) (q) :=
  slot hd hk H t K i s q * f (view hd hk H t K strict i s q)

theorem read_cont (i : H.J) (f : C(Chart.T k,ℝ)) :
    Continuous (Function.uncurry (readTest hd hk H t K strict i f)) :=
  (slot_cont hd hk H t K i).mul (f.continuous.comp (view_cont hd hk H t K strict i))

theorem single_read (i : H.J) (f : C(Chart.T k,ℝ)) :
    (∫ x, f x ∂singleMeasure hd hk H t K strict i) =
      ∫ s, ∫ q, readTest hd hk H t K strict i f s q ∂Γ.val ∂(H.U i).toMeasure := by
  rw [singleMeasure,integral_map_of_stronglyMeasurable
    (view_cont hd hk H t K strict i).measurable f.continuous.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (slot_cont hd hk H t K i).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (slot_pos hd hk H t K strict _ _ _).le,smul_eq_mul]
  exact integral_prod _ ((read_cont hd hk H t K strict i f).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

theorem single_prob (i : H.J) : IsProbabilityMeasure (singleMeasure hd hk H t K strict i) := by
  have e := single_read hd hk H t K strict i (1 : C(Chart.T k,ℝ))
  have m : (singleMeasure hd hk H t K strict i Set.univ).toReal = 1 := by
    have one (s) : (∫ q, readTest hd hk H t K strict i 1 s q ∂Γ.val) = 1 := by
      simp only [readTest,_root_.one_apply,mul_one]
      exact slot_mass hd hk H t K i s
    have a : (∫ s, ∫ q, readTest hd hk H t K strict i 1 s q ∂Γ.val ∂(H.U i).toMeasure) = 1 :=
      (integral_congr_ae (Eventually.of_forall one)).trans (by simp)
    simpa [Measure.real] using e.trans a
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp m⟩

def inputMeasure : Measure (Chart.T k) :=
  Measure.sum fun i => ENNReal.ofReal (H.ν.w i) • singleMeasure hd hk H t K strict i

theorem input_prob : IsProbabilityMeasure (inputMeasure hd hk H t K strict) := by
  constructor
  have unit (i) := (single_prob hd hk H t K strict i).measure_univ
  rw [inputMeasure,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [_root_.smul_apply,unit,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => H.ν.nonneg i),H.ν.total,ENNReal.ofReal_one]

def inputLaw : ProbabilityMeasure (Chart.T k) :=
  ⟨inputMeasure hd hk H t K strict,input_prob hd hk H t K strict⟩

theorem input_read (f : C(Chart.T k,ℝ)) :
    (∫ x, f x ∂(inputLaw hd hk H t K strict).toMeasure) =
      avg H.ν (fun i => ∫ s, ∫ q, readTest hd hk H t K strict i f s q ∂Γ.val ∂(H.U i).toMeasure) := by
  have int : Integrable f (inputLaw hd hk H t K strict).toMeasure :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change Integrable f (Measure.sum _) at int
  refine (hasSum_integral_measure int).tsum_eq.symm.trans ?_
  rw [tsum_fintype]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal (H.ν.nonneg _),
    smul_eq_mul,single_read,avg]

#print axioms input_read
end Response.ERLower.WordKernel

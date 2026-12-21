module

public import SATEnergyEdgeCap
public import SATEnergyWholeAverages
public import SATReverseEdgeTrial
@[expose] public section

/-! True integrable prices on untruncated physical flags. The two
single-report prices and the two actual errors are transported through
the same map, not through a comparison marginal. -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER
variable {d : ℕ} {Γ : SignedReports d}
set_option maxHeartbeats 520000

theorem unit_range (h : CountableFixed d Γ) (s : Bool) (j : L d) :
    0 ≤ unitCost Γ s j ∧ unitCost Γ s j ≤ -log (portPrior j) := by
  have hi := (canonical_cont j).integrable_of_hasCompactSupport
    (μ:=(Γ s : Measure (Q d))) (HasCompactSupport.of_compactSpace _)
  have hh := (Real.continuous_mul_log.comp (canonical_cont j)).integrable_of_hasCompactSupport
    (μ:=(Γ s : Measure (Q d))) (HasCompactSupport.of_compactSpace _)
  change Integrable (fun q => cash (canonical j q)) _ at hh
  have ho := canonical_one h s j
  constructor
  · have hc := integral_mono (hi.mul_const (1+log 1)) (hh.add (integrable_const 1))
      (fun t => cash_support (canonical_nn j t) zero_lt_one)
    simp only [Pi.add_apply,log_one,add_zero,mul_one] at hc
    rw [integral_add hh (integrable_const _),ho,integral_const] at hc
    unfold unitCost
    simp at hc
    linarith
  · have hu (q : Q d) : cash (canonical j q) ≤ canonical j q * -log (portPrior j) := by
      by_cases hj : Live j
      · by_cases hx : (compactPosteriorCoeff j q : ℝ) = 0
        · simp [canonical,cash,hj,hx]
        have hs : (compactPosteriorCoeff j q : ℝ) ≤ 1 := by
          change ((Real.toNNReal (q.val j : ℝ)) : ℝ) ≤ 1
          rw [Real.coe_toNNReal _ (q.val j).2.1]
          exact (q.val j).2.2
        refine mul_le_mul_of_nonneg_left ?_ (canonical_nn j q)
        rw [canonical,ite_eq_left hj,log_div hx (live_prior.mp hj).ne']
        linarith only [Real.log_nonpos (NNReal.coe_nonneg _) hs]
      have hz := neg_nonneg.mpr (log_nonpos (prior_bounds j).1 (prior_bounds j).2)
      simpa [canonical,cash,hj] using hz
    have hc := integral_mono hh (hi.mul_const _) hu
    rw [integral_mul_const,ho,one_mul] at hc
    exact hc

theorem paid_unit (h : CountableFixed d Γ) (s : Bool) :
    Integrable (unitCost Γ s) (signedActualEdgeLaw d) := by
  apply (paid_port d).mono' (measurable_of_countable _).aestronglyMeasurable
  exact ae_of_all _ fun j => by
    rw [Real.norm_eq_abs,abs_of_nonneg (unit_range h s j).1]
    exact (unit_range h s j).2

theorem paid_gap (h : CountableFixed d Γ) (K : HalfReader d) (s : Bool) :
    Integrable (legGap h K s) (signedActualEdgeLaw d) := by
  let _ := portProb d
  apply (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
  exact ae_of_all _ fun j => by
    rw [legGap,Real.norm_eq_abs,abs_of_nonneg (jointEventTV_nonneg ..)]
    exact jointEventTV_le_one ..

theorem atomic_payment {X : Type} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {a : ℝ} (h : HasSum (fun x => μ.real {x} * f x) a) :
    Integrable f μ ∧ ∫ x,f x ∂μ = a := by
  have hi : Integrable f μ := by
    rw [←Measure.sum_smul_dirac μ]
    refine integrable_sum_dirac (fun _ => measure_ne_top _ _) ?_
    simpa only [norm_mul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,
      measureReal_def] using h.summable.norm
  exact ⟨hi,(atomic_real hi).unique h⟩

theorem paid_pair (h : CountableFixed d Γ) :
    Integrable (edgePrice Γ) (signedActualEdgeLaw d) ∧
      ∫ j,edgePrice Γ j ∂signedActualEdgeLaw d = pairCharge Γ := by
  let _ := portProb d
  exact atomic_payment (pair_credit h)

def cutFlag (d : ℕ) (z : Flag) : L d := edgeLetter d (z.2.1,z.1) z.2.2

theorem cut_meas (d : ℕ) : Measurable (cutFlag d) := by
  refine measurable_fst.prodMk (Measurable.prodMk ?_ (measurable_snd.comp measurable_snd))
  change Measurable (fun z : Flag => fun i : Fin (d+1) => (actualShapeReport i.val z.2.1.1,
      actualShapeReport i.val z.2.1.2.1,actualShapeReport i.val z.2.1.2.2))
  exact Measurable.of_eval fun i => (((actualShapeReport_measurable i.val).prodMap
      ((actualShapeReport_measurable i.val).prodMap (actualShapeReport_measurable i.val))).comp
      (measurable_fst.comp measurable_snd))

theorem cut_preserves (d : ℕ) :
    MeasurePreserving (cutFlag d) edgeFlags (signedActualEdgeLaw d) := by
  refine ⟨cut_meas d,?_⟩
  rw [edgeFlags,Measure.map_map (cut_meas d) flag_meas]
  rfl

theorem valid_flag (d : ℕ) :
    ∀ᵐ x ∂bareMarkLaw,∀ i,socketMass x.1 i ≠ 0 → portPrior (edgeLetter d x i) ≠ 0 := by
  let _ := portProb d
  have hp : ∀ᵐ j ∂signedActualEdgeLaw d,portPrior j ≠ 0 :=
    (ae_positive_atomic_mass _).mono fun j hj =>
      (ENNReal.toReal_pos hj (measure_ne_top _ _)).ne'
  exact flag_ae (P:=fun z => portPrior (cutFlag d z) ≠ 0)
    (((measurable_of_countable portPrior).comp (cut_meas d)) (measurableSet_singleton 0)).compl
    ((cut_preserves d).quasiMeasurePreserving.ae hp)

#print axioms paid_pair
#print axioms unit_range
#print axioms valid_flag
end Response.SATModel.ReverseReport.Cavity

module

public import SATEnergyReadingCode
@[expose] public section

/-! Per-edge penalty of exposing both labels. The estimator of the
binary pair does not learn the sign; its expected logarithmic score
is unchanged under the extra independent sign. -/
noncomputable section
open scoped Classical Topology ENNReal MeasureTheory
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal
variable {d : ℕ}
set_option maxHeartbeats 650000

theorem atomic_real {X : Type} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) :
    HasSum (fun x => μ.real {x} * f x) (∫ x,f x ∂μ) := by
  rw [←Measure.sum_smul_dirac μ] at hf
  have h := hasSum_integral_measure hf
  simpa only [integral_smul_measure,integral_dirac,smul_eq_mul,
    Measure.sum_smul_dirac,Measure.real] using h

theorem paid_port (d : ℕ) :
    Integrable (fun j => -log (portPrior j)) (signedActualEdgeLaw d) := by
  let _ := portProb d
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · have h := signedActualEdgeEntropy_finite d
    rw [countableEntropy_eq_lintegral] at h
    exact lt_top_iff_ne_top.mpr h
  · exact ae_of_all _ fun j => neg_nonneg.mpr (log_nonpos measureReal_nonneg
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))

theorem paid_tag (d : ℕ) (s : Bool) :
    Integrable (tagLog (d:=d) s) (signedActualEdgeLaw d) := by
  let _ := portProb d
  apply (paid_port d).mono' (measurable_of_countable _).aestronglyMeasurable
  filter_upwards [ae_positive_atomic_mass (signedActualEdgeLaw d)] with j hj
  have hp : 0 < portPrior j := ENNReal.toReal_pos hj (measure_ne_top _ _)
  have ht : (tagMass (d:=d) s (tag s j)).toReal ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [tagLog,Real.norm_eq_abs,abs_of_nonpos (log_nonpos ENNReal.toReal_nonneg ht)]
  exact neg_le_neg (log_le_log hp (live_tag s j))

theorem paid_hidden (d : ℕ) : Integrable (hiddenPrice (d:=d)) (signedActualEdgeLaw d) := by
  exact ((paid_tag d true).add (paid_tag d false)).add (paid_port d) |>.congr
    (ae_of_all _ fun _ => (sub_eq_add_neg _ _).symm)

def hiddenAverage (d : ℕ) := ∫ j,hiddenPrice j ∂signedActualEdgeLaw d

theorem protected_le (b : Guess d) (ε : ℝ) (he : 0 < ε) :
    hiddenAverage d ≤ (∫ j,-log (b.p j.2.1 j.2.2 + ε) ∂signedActualEdgeLaw d) + 4*ε := by
  let _ := portProb d
  have hi : Integrable (fun j : L d => -log (b.p j.2.1 j.2.2 + ε)) (signedActualEdgeLaw d) :=
    (integrable_const _).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun j => b.bound he _ _)
  have hk := atomic_real (((paid_hidden d).sub hi).add (integrable_const (1:ℝ)))
  have hT := offer_total b ε he
  have hfin := (hT.trans_lt ENNReal.ofReal_lt_top).ne
  have hg := (ENNReal.summable_toReal hfin).hasSum
  have hc := hasSum_le (fun j => by simp only [Pi.add_apply,Pi.sub_apply,sub_neg_eq_add]; exact offer_single b ε he j) hk hg
  rw [← ENNReal.tsum_toReal_eq (fun i => (_root_.ne_top_of_tsum_ne_top (α := ENNReal)) hfin i)] at hc
  have hn := hc.trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hT)
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1+4*ε)] at hn
  rw [integral_add' ((paid_hidden d).sub hi) (integrable_const _), integral_sub' (paid_hidden d) hi,
      integral_const,probReal_univ,one_smul] at hn
  unfold hiddenAverage
  linarith only [hn]

theorem paid_edge (d : ℕ) :
    hiddenAverage d ≤ H rootedClauseWarningLaw
      (Prediction.predict rootedClauseWarningLaw colour (bareFilter d)) := by
  let _ := rootedClause_actual_probability
  obtain ⟨b,hb⟩ := Forecast.recover rootedClauseWarningLaw (bare_meas d) literalEdgeBits_measurable
  apply le_of_forall_pos_le_add
  intro ε he
  have h₀ : 0 < ε/4 := by positivity
  have h := protected_le b (ε/4) h₀
  have eq : (∫ j,-log (b.p j.2.1 j.2.2 + ε/4) ∂signedActualEdgeLaw d) =
      ∫ x,-log (b.p (bareCode d x) (literalEdgeBits x) + ε/4) ∂rootedClauseWarningLaw := by
    unfold signedActualEdgeLaw
    rw [integral_map (signedActualEdgeReport_measurable d).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    change (∫ z,-log (b.p (bareCode d z.1) (literalEdgeBits z.1) + ε/4)
      ∂(rootedClauseWarningLaw.prod (probeMeasure fairBitLaw))) = _
    rw [integral_fun_fst (fun x => -log (b.p (bareCode d x) (literalEdgeBits x) + ε/4))]
    rw [probReal_univ,one_smul]
  rw [eq,show 4*(ε/4)=ε by ring] at h
  have hh : event literalEdgeBits = colour := by
    funext i w
    unfold event colour
    split <;> rfl
  rw [hh] at hb
  exact h.trans (add_le_add_left (hb _ h₀) _)

theorem edge_error (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ d in atTop, hiddenAverage d ≤ H clauseBareLaw socketMass + ε := by
  filter_upwards [physical_four_entropy.eventually
    (gt_mem_nhds (lt_add_of_pos_right _ he))] with d hd
  exact (paid_edge d).trans hd.le

#print axioms paid_edge
#print axioms edge_error
end Response.SATModel.ReverseReport.Cavity

module

public import Response.SAT.Node
@[expose] public section

/-!
A selected scalar solution is defined by its half-initialized orbit, not by
uniqueness among all stationary laws. The iteration and the channel problem
share exactly the same scalar transform and Poisson arm distribution.
-/

noncomputable section
open MeasureTheory Filter Finset
open scoped Topology ENNReal
namespace Response.SATModel
open ER (Law UnitInterval)

def moment (P : Law) (j : ℕ) : ℝ := ∫ x, x.val ^ j ∂P.toMeasure

def invMoment (P : Law) : ℝ := ∫ x, (1 - x.val)⁻¹ ∂P.toMeasure

def half : Law := ⟨Measure.dirac ⟨1/2, by constructor <;> norm_num⟩, inferInstance⟩

def orbit (α : ℝ) : ℕ → Law
  | 0 => half
  | j+1 => SAT.scalar (3*α/2) (orbit α j)

def Selected (α : ℝ) (P : Law) : Prop := Tendsto (orbit α) atTop (𝓝 P)

theorem selected_unique {α : ℝ} {P Q : Law} (h : Selected α P) (k : Selected α Q) : P = Q :=
  tendsto_nhds_unique h k

theorem half_moment (j : ℕ) : moment half j = (1/2:ℝ)^j := by
  change (∫ x : UnitInterval, x.val ^ j ∂Measure.dirac ⟨1/2, by constructor <;> norm_num⟩) = _
  rw [integral_dirac]

theorem moment_scalar (d : ℝ) (P : Law) (j : ℕ) :
    moment (SAT.scalar d P) j = ∫ p, (SAT.update p.1.val p.2.val)^j
      ∂SAT.independent (SAT.armPrior d P) (SAT.armPrior d P) := by
  unfold moment SAT.scalar
  change (∫ x, x.val ^ j ∂Measure.map (Function.uncurry SAT.report) _) = _
  rw [integral_map_of_stronglyMeasurable SAT.report_meas (by fun_prop)]
  rfl

theorem continuous_moment (j : ℕ) : Continuous (fun P => moment P j) :=
  ProbabilityMeasure.continuous_integral
    (BoundedContinuousFunction.mkOfCompact
      (ContinuousMap.mk (fun x : UnitInterval => x.val ^ j) (by fun_prop)))

theorem moment_mem (P : Law) (j : ℕ) : moment P j ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact integral_nonneg fun x => pow_nonneg x.property.1 j
  · have h := integral_mono (μ := P.toMeasure) (f := fun x => x.val ^ j)
      (SAT.compact_int (by fun_prop)) (integrable_const 1)
      (fun x => pow_le_one₀ x.property.1 x.property.2)
    simpa [moment] using h

theorem moment_box_limit {P : Law} {Q : ℕ → Law} (h : Tendsto Q atTop (𝓝 P))
    {j : ℕ} {a b : ℝ} (hb : ∀ᶠ i in atTop, moment (Q i) j ∈ Set.Icc a b) :
    moment P j ∈ Set.Icc a b :=
  isClosed_Icc.mem_of_tendsto ((continuous_moment j).continuousAt.tendsto.comp h) hb

/-- Use geometric partial sums: they test an atom at 1, unlike the totalized
real inverse. This distinction is needed when passing to weak limits. -/
theorem power_budget {P : Law} {C : ℝ} :
    (∀ n, ∑ j ∈ range n, moment P j ≤ C) ↔ SAT.Regular P ∧ invMoment P ≤ C := by
  let f := fun (j : ℕ) (x : UnitInterval) => x.val ^ j
  have hi (j : ℕ) : Integrable (f j) P.toMeasure := SAT.compact_int (by unfold f; fun_prop)
  have hp (j : ℕ) : 0 ≤ᵐ[P.toMeasure] f j :=
    Eventually.of_forall fun x => pow_nonneg x.property.1 j
  constructor
  · intro hb
    have hs := summable_of_sum_range_le (fun n => (moment_mem P n).1) hb
    let F := fun x => ∑' j, ENNReal.ofReal (f j x)
    have hm : Measurable F := by unfold F f; fun_prop
    have he : (∫⁻ x, F x ∂P.toMeasure) = ENNReal.ofReal (∑' j, moment P j) := by
      unfold F
      rw [lintegral_tsum (fun i => (hi i).aemeasurable.ennreal_ofReal),
        ENNReal.ofReal_tsum_of_nonneg (fun n => (moment_mem P n).1) hs]
      exact tsum_congr fun j => (ofReal_integral_eq_lintegral_ofReal (hi j) (hp j)).symm
    have hfin : (∫⁻ x, F x ∂P.toMeasure) < ⊤ := he.trans_lt ENNReal.ofReal_lt_top
    have hlt : ∀ᵐ x ∂P.toMeasure, x.val < 1 := by
      filter_upwards [ae_lt_top hm hfin.ne] with x hx
      by_contra! h
      have hx1 := le_antisymm x.property.2 h
      simp [F,f,hx1] at hx
    have heq : (∫⁻ x, ENNReal.ofReal (1 - x.val)⁻¹ ∂P.toMeasure) =
        ∫⁻ x, F x ∂P.toMeasure := by
      apply lintegral_congr_ae
      filter_upwards [hlt] with x hx
      unfold F f
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg x.property.1 n)
        (summable_geometric_of_lt_one x.property.1 hx), tsum_geometric_of_lt_one x.property.1 hx]
    have hp' : 0 ≤ᵐ[P.toMeasure] fun x => (1 - x.val)⁻¹ :=
      Eventually.of_forall fun x => inv_nonneg.mpr (sub_nonneg.mpr x.property.2)
    have hi' : Integrable (fun x => (1 - x.val)⁻¹) P.toMeasure :=
      ⟨by fun_prop,(hasFiniteIntegral_iff_ofReal hp').mpr (heq.trans_lt hfin)⟩
    refine ⟨⟨hlt,hi'⟩,?_⟩
    have ha := (ofReal_integral_eq_lintegral_ofReal hi' hp').trans (heq.trans he)
    exact le_trans (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun n => (moment_mem P n).1) |>.mp ha.le)
      (hs.tsum_le_of_sum_range_le hb)
  · rintro ⟨⟨ha,hh⟩,hc⟩ n
    change (∑ j ∈ range n, ∫ x, f j x ∂P.toMeasure) ≤ C
    rw [← integral_finsetSum _ (fun j _ => hi j)]
    refine le_trans (integral_mono_ae (integrable_finsetSum _ (fun j _ => hi j)) hh ?_) hc
    filter_upwards [ha] with x hx
    rw [← tsum_geometric_of_lt_one x.property.1 hx]
    exact (summable_geometric_of_lt_one x.property.1 hx).sum_le_tsum _
      (fun j _ => pow_nonneg x.property.1 j)

theorem inverse_limit {P : Law} {Q : ℕ → Law} (h : Tendsto Q atTop (𝓝 P)) {C : ℝ}
    (hb : ∀ᶠ i in atTop, SAT.Regular (Q i) ∧ invMoment (Q i) ≤ C) :
    SAT.Regular P ∧ invMoment P ≤ C := by
  apply power_budget.mp
  intro n
  have hc : Continuous (fun R => ∑ j ∈ range n, moment R j) :=
    continuous_finsetSum _ (fun j _ => continuous_moment j)
  exact le_of_tendsto (hc.continuousAt.tendsto.comp h)
    (hb.mono fun _ hi => power_budget.mpr hi n)

end Response.SATModel

#print axioms Response.SATModel.moment_scalar
#print axioms Response.SATModel.inverse_limit

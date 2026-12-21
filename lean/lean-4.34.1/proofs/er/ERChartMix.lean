module

public import ERChartCompact
@[expose] public section

/-! Segment comparisons on a calibrated fibre. The normalization of
a postulated output law is tested against the same continuous scalar
moments used to define the fibre. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

variable {μ ν : ProbabilityMeasure (T k)} {P : ER.Law}

theorem mix_read (f : T k → ℝ) (cf : Continuous f) {r : ℝ}
    (hμ : (∫ x, f x ∂μ.toMeasure) = r) (hν : (∫ x, f x ∂ν.toMeasure) = r)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x ∂(mixPhysical μ ν t).toMeasure) = r := by
  have int (ρ : ProbabilityMeasure (T k)) (s : ℝ) :
      Integrable f (ENNReal.ofReal s • ρ.toMeasure) :=
    (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
      ENNReal.ofReal_ne_top
  rw [compact_mix_measure μ ν ht,integral_add_measure (int μ _) (int ν _),integral_smul_measure,
    integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),
    ENNReal.toReal_ofReal ht.1,smul_eq_mul,smul_eq_mul,hμ,hν]
  ring

theorem Balanced.mix (hμ : Balanced P μ) (hν : Balanced P ν)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : Balanced P (mixPhysical μ ν t) := by
  refine ⟨fun g => mix_read _ (g.continuous.comp continuous_fst) (hμ.1 g) (hν.1 g) ht,?_⟩
  intro g a
  exact mix_read _ ((g.continuous.comp continuous_fst).mul ((col k).P a).continuous)
    (hμ.2 g a) (hν.2 g a) ht

def reflect : C(UnitInterval,UnitInterval) :=
  ⟨fun x => ⟨1-x.val,sub_nonneg.mpr x.property.2,sub_le_self _ x.property.1⟩,
    (continuous_const.sub continuous_subtypeVal).subtype_mk _⟩

theorem Balanced.difference (hμ : Balanced P μ) (hν : Balanced P ν) :
    CompactBalance (u k) (col k).P (reportDifference ν μ) := by
  constructor
  · intro g
    rw [report_difference_apply,sub_eq_zero]
    exact (hν.1 (g.comp reflect)).trans (hμ.1 (g.comp reflect)).symm
  · intro g a
    rw [report_difference_apply,sub_eq_zero]
    exact (hν.2 (g.comp reflect) a).trans (hμ.2 (g.comp reflect) a).symm

theorem scaled (x : T k) :
    scaledPrior (1/k) (u k) x = (1-x.1.val)/(k:ℝ) := by
  change 1/(k:ℝ) * (1-x.1.val) = _
  ring

include hk in
theorem separates ⦃x y : T k⦄ (ne : x ≠ y) :
    ∃ i, reportCoordinate (scaledPrior (1/k) (u k)) (col k).P i x ≠
      reportCoordinate (scaledPrior (1/k) (u k)) (col k).P i y := by
  by_contra! h
  apply ne
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun a => h (some a)))
  have e := h none
  rw [reportCoordinate,scaled,scaled] at e
  have kp : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact sub_right_inj.mp ((div_left_inj₀ kp).mp e)

theorem mix_zero (μ ν : ProbabilityMeasure (T k)) : mixPhysical μ ν 0 = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [compact_mix_measure μ ν (by norm_num)]
  simp

theorem potential_eq (μ ν : ProbabilityMeasure (T k)) (d t : ℝ) :
    compactERPotential hk (col k) (u k) μ ν d t = value hk d (mixPhysical μ ν t) := rfl

theorem potential_max (hμ : Balanced P μ) (hν : Balanced P ν)
    (maximal : ∀ τ, Balanced P τ → value hk d τ ≤ value hk d μ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), compactERPotential hk (col k) (u k) μ ν d t ≤
      compactERPotential hk (col k) (u k) μ ν d 0 := by
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi (0:ℝ) := self_mem_nhdsWithin
  filter_upwards [pos, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with t ht ht'
  rw [potential_eq,potential_eq,mix_zero]
  exact maximal _ (hμ.mix hν ⟨le_of_lt ht,le_of_lt ht'⟩)

#print axioms potential_max
#print axioms Balanced.difference
end Response.ERLower.Chart

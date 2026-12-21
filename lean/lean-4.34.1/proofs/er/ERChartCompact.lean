module

public import ERChart
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
@[expose] public section

/-! The calibrated fibre of a scalar law is compact. Its graph is
closed jointly in the law and the report measure. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

theorem read_cont {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → ℝ} (cf : Continuous f) :
    Continuous (fun μ : ProbabilityMeasure X => ∫ x, f x ∂μ.toMeasure) :=
  ProbabilityMeasure.continuous_integral
    (BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk f cf))

theorem star_cont (n : ℕ) : Continuous (star hk n) := by
  have h : Continuous (fun μ : ProbabilityMeasure (T k) => ProbabilityMeasure.pi
      (α := fun _ : Fin n => T k) (fun _ => μ)) :=
    ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id)
  exact (read_cont (compactStarRead hk (col k) (u k) n).continuous).comp h

theorem edge_cont : Continuous (fun μ : ProbabilityMeasure (T k) =>
    compactEdgeMixed (compactColourKernel hk (col k) (u k)) μ μ) := by
  have h : Continuous (fun μ : ProbabilityMeasure (T k) => μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  exact (read_cont (compactColourKernel hk (col k) (u k)).continuous).comp h

theorem value_cont (hd : 0 < d) : Continuous (value hk d) := by
  unfold value
  refine Continuous.sub ?_ (continuous_const.mul (edge_cont hk))
  refine continuous_tsum (fun n => continuous_const.mul (star_cont hk n)) (star_summable hd) ?_
  intro n μ
  rw [norm_mul,Real.norm_eq_abs (poissonMass d n),abs_of_nonneg (mass_nonneg hd.le n),
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (star_bound hk n μ) (mass_nonneg hd.le n)

theorem balanced_closed :
    IsClosed {z : ER.Law × ProbabilityMeasure (T k) | Balanced z.1 z.2} := by
  let mass (g : C(UnitInterval,ℝ)) := {z : ER.Law × ProbabilityMeasure (T k) |
    (∫ t, g t.1 ∂z.2.toMeasure) = ∫ s, g s ∂z.1.toMeasure}
  let colour (g : C(UnitInterval,ℝ)) (a : Fin k) := {z : ER.Law × ProbabilityMeasure (T k) |
    (∫ t, g t.1 * t.2.val a ∂z.2.toMeasure) = ∫ s, g s * ((1-s.val)/(k:ℝ)) ∂z.1.toMeasure}
  rw [show {z : ER.Law × ProbabilityMeasure (T k) | Balanced z.1 z.2} =
    (⋂ g, mass g) ∩ (⋂ g, ⋂ a, colour g a) by ext; simp [Balanced,mass,colour]]
  refine IsClosed.inter (isClosed_iInter fun g => ?_)
    (isClosed_iInter fun g => isClosed_iInter fun a => ?_)
  · exact isClosed_eq ((read_cont (g.continuous.comp continuous_fst)).comp continuous_snd)
      ((read_cont g.continuous).comp continuous_fst)
  · have ct : Continuous (fun t : T k => g t.1 * t.2.val a) :=
      (g.continuous.comp continuous_fst).mul ((col k).P a).continuous
    have cs : Continuous (fun s : UnitInterval => g s * ((1-s.val)/(k:ℝ))) := by fun_prop
    exact isClosed_eq ((read_cont ct).comp continuous_snd) ((read_cont cs).comp continuous_fst)

theorem balanced_limit {I : Type} {L : Filter I} [NeBot L] {P : I → ER.Law}
    {μ : I → ProbabilityMeasure (T k)} {Q : ER.Law} {ν : ProbabilityMeasure (T k)}
    (hP : Tendsto P L (𝓝 Q)) (hμ : Tendsto μ L (𝓝 ν))
    (good : ∀ᶠ i in L, Balanced (P i) (μ i)) : Balanced Q ν :=
  balanced_closed.mem_of_tendsto (hP.prodMk_nhds hμ) good

theorem balanced_compact (P : ER.Law) :
    IsCompact {μ : ProbabilityMeasure (T k) | Balanced P μ} :=
  (balanced_closed.preimage (continuous_const.prodMk continuous_id :
    Continuous (fun μ : ProbabilityMeasure (T k) => (P,μ)))).isCompact

theorem maximum (hd : 0 < d) {P : ER.Law} {μ₀ : ProbabilityMeasure (T k)} (h : Balanced P μ₀) :
    ∃ μ : ProbabilityMeasure (T k), Balanced P μ ∧
      ∀ ν, Balanced P ν → value hk d ν ≤ value hk d μ :=
  (balanced_compact P).exists_isMaxOn ⟨μ₀,h⟩ (value_cont hk hd).continuousOn

#print axioms maximum
#print axioms balanced_limit
end Response.ERLower.Chart

module

public import SATEnergyReportSensitivity
public import SATReverseTensorTV
@[expose] public section

/-! Relative entropy with a finite hidden alphabet. Domination is a
calculation device only. In particular zero-mass types are allowed. -/
noncomputable section
open scoped Classical Topology
open Finset MeasureTheory Response.SATGraph Filter
namespace Response.SATModel.ReverseReport.Cavity
variable {I X : Type} [Fintype I] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {P : I → Measure X} [∀ i, IsProbabilityMeasure (P i)] {a : I → ℝ} {x : X → I → ℝ}

theorem Densities.info_eq (hx : Densities μ a P x) (ha : ∀ i,0 ≤ a i) :
    info a P = hrow a - H μ x := by
  unfold info
  congr 1
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm ?_ (abs_nonneg _)
  apply ge_of_tendsto (show Tendsto (fun ε : ℝ => ε * (∑ i, a i))
      (𝓝[>] 0) (𝓝 0) by simpa using
      ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (∑ i, a i)))
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨C,_,hc⟩ := tv_two I ε he
  simpa only [tv_self, mul_zero, Finset.sum_const_zero, add_zero] using
    hc (fun i => inferInstance) (fun i => inferInstance) (packets_read ha P) hx ha

structure ChannelDensity (μ : Measure X) (P : I → Measure X) (z : I → X → ℝ) : Prop where
  nn : ∀ i, ∀ᵐ u ∂μ, 0 ≤ z i u
  int : ∀ i, Integrable (z i) μ
  read : ∀ i s, MeasurableSet s → ∫ u in s, z i u ∂μ = (P i).real s

variable {z : I → X → ℝ}
omit [IsFiniteMeasure μ] [∀ i, IsProbabilityMeasure (P i)] in
theorem ChannelDensity.weighted (hz : ChannelDensity μ P z) (ha : ∀ i, 0 ≤ a i) :
    Densities μ a P (fun u i => a i * z i u) := by
  refine ⟨⟨(ae_all_iff.mpr hz.nn).mono fun u h i => mul_nonneg (ha i) (h i),
    fun i => (hz.int i).const_mul (a i)⟩,?_⟩
  intro i s hs
  rw [integral_const_mul,hz.read i s hs]

omit [Fintype I] [IsFiniteMeasure μ] in
theorem ChannelDensity.integral_one (hz : ChannelDensity μ P z) (i : I) :
    ∫ u, z i u ∂μ = 1 := by
  simpa using hz.read i Set.univ MeasurableSet.univ

theorem ChannelDensity.mixture_cash (hz : ChannelDensity μ P z) (ha : ∀ i, 0 ≤ a i)
    (hone : ∑ i, a i = 1) (hi : ∀ i, Integrable (fun u => cash (z i u)) μ)
    (hh : Integrable (fun u => cash (∑ i, a i * z i u)) μ) :
    (∫ u, cash (∑ i, a i * z i u) ∂μ) =
      (∑ i, a i * ∫ u, cash (z i u) ∂μ) - info a P := by
  rw [(hz.weighted ha).info_eq ha]
  have h (i : I) : Integrable (fun u => cash (a i * z i u)) μ := by
    simp_rw [scale_cash]
    exact ((hi i).const_mul _).add ((hz.int i).const_mul _)
  have term (i : I) : (∫ u, cash (a i * z i u) ∂μ) =
      a i * (∫ u, cash (z i u) ∂μ) + cash (a i) := by
    simp_rw [scale_cash]
    rw [integral_add ((hi i).const_mul _) ((hz.int i).const_mul _),
      integral_const_mul,integral_const_mul,hz.integral_one,mul_one]
  unfold H hrow
  rw [hone,integral_sub hh (integrable_finsetSum _ (fun i _ => h i)),
      integral_finsetSum _ (fun i _ => h i)]
  simp_rw [term]
  rw [sum_add_distrib,show cash 1 = 0 by simp [cash]]
  ring

theorem info_pi_tv (I : Type) [Fintype I] (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type} [MeasurableSpace X] {n : ℕ} (a : I → ℝ)
      (P Q : I → Fin n → Measure X)
      [∀ i j, IsProbabilityMeasure (P i j)] [∀ i j, IsProbabilityMeasure (Q i j)],
      (∀ i,0 ≤ a i) → ∑ i,a i = 1 →
      |info a (fun i => Measure.pi (P i)) - info a (fun i => Measure.pi (Q i))| ≤
        ε + C * ∑ i,a i * ∑ j, jointEventTV (P i j) (Q i j) := by
  obtain ⟨C,hC,h⟩ := info_tv I ε he
  refine ⟨C,hC,?_⟩
  intro X _ n a P Q hp hq ha h1
  refine (h a (fun i => Measure.pi (P i)) (fun i => Measure.pi (Q i)) ha).trans ?_
  rw [h1,mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (finite_tensor_tv _ _ _) (ha i)) hC)

#print axioms ChannelDensity.mixture_cash
#print axioms info_pi_tv
end Response.SATModel.ReverseReport.Cavity

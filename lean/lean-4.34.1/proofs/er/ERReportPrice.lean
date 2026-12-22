module

public import ERReportFactory
public import Response.ER.Iid
public import Response.SATGraph.Recenter
public import Response.SATGraph.PosteriorBill
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section

/-! The physical finite address report is a probability measure on the
simplex. Its iid read price is literally the packet price tested in the
finite calculation, not a replacement functional. -/

open scoped BigOperators ENNReal Topology BoundedContinuousFunction
open MeasureTheory Finset
open Response.ER Response.ER.Probe Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {I J X A U : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype U]
variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Push the finite address law onto the space where it is read. -/
def atoms (p : Probe.Law I) (r : I → X) : Measure X :=
  ∑ i, ENNReal.ofReal (p.w i) • Measure.dirac (r i)

omit [MeasurableSingletonClass X] in
theorem atoms_apply (p : Probe.Law I) (r : I → X) (s : Set X) (hs : MeasurableSet s) :
    atoms p r s = (by classical exact ∑ i, if r i ∈ s then ENNReal.ofReal (p.w i) else 0) := by
  classical
  rw [atoms, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.smul_apply, Measure.dirac_apply' _ hs]
  by_cases h : r i ∈ s
  · simp [h]
  · simp [h]

instance atoms_probability (p : Probe.Law I) (r : I → X) :
    IsProbabilityMeasure (atoms p r) where
  measure_univ := by
    rw [atoms_apply _ _ _ MeasurableSet.univ]
    simp only [Set.mem_univ, ite_true]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nonneg i), p.total, ENNReal.ofReal_one]

theorem atoms_read (p : Probe.Law I) (r : I → X) (f : X → ℝ) :
    ∫ x, f x ∂atoms p r = Probe.avg p (fun i => f (r i)) := by
  rw [atoms, integral_finsetSum_measure]
  · simp [Probe.avg, ENNReal.toReal_ofReal, p.nonneg, smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

omit [MeasurableSingletonClass X] in
theorem pi_atoms [DecidableEq J] (p : Probe.Law I) (r : I → X) :
    Measure.pi (fun _ : J => atoms p r) =
      atoms (Probe.iid p J) (fun f j => r (f j)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [atoms_apply _ _ _ (MeasurableSet.univ_pi hs)]
  simp_rw [atoms_apply p r _ (hs _)]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [show ENNReal.ofReal ((Probe.iid p J).w f) = ∏ j, ENNReal.ofReal (p.w (f j)) by
    exact ENNReal.ofReal_prod_of_nonneg (fun j _ => p.nonneg (f j))]
  by_cases hf : ∀ j, r (f j) ∈ s j
  · simp [hf]
  · obtain ⟨j, hj⟩ := not_forall.mp hf
    rw [ite_eq_right (by simpa only [Set.mem_univ_pi] using hf)]
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm

/-- The empirical posterior at each *physical* address, including any
calibration already supplied by the centered finite row. -/
def centeredChannel {p : Probe.Law A} {μ : Probe.Law I} (C : Centered μ p) : Channel A :=
  ⟨atoms μ (fun i => ⟨(C.row i).w, (C.row i).nonneg, (C.row i).total⟩),
    atoms_probability _ _⟩

theorem centeredChannel_calibrated {p : Probe.Law A} {μ : Probe.Law I} (C : Centered μ p) :
    Calibrated (centeredChannel C) p := by
  intro a
  exact (atoms_read μ _ (fun q : Posterior A => q.val a)).trans (C.cal a)

variable {k : ℕ}

/-- Cash is evaluated on the actual density, with no centering or rescaling
of the paid branch after forming the independent product. -/
def packetTest (B : Packet A U k) (p : A → ℝ) (q : Fin k → Posterior A) : ℝ :=
  cash (Probe.avg B.law fun u => normalizer p (B.request u) * ∏ j, (q j).val (B.request u j))

theorem packetTest_continuous (B : Packet A U k) (p : A → ℝ) :
    Continuous (packetTest B p) := by
  have hprod (u : U) :
      Continuous (fun q : Fin k → Posterior A => ∏ j, (q j).val (B.request u j)) := by
    refine continuous_finsetProd (Finset.univ : Finset (Fin k)) ?_
    intro j _
    exact (continuous_apply (B.request u j)).comp (continuous_subtypeVal.comp (continuous_apply j))
  have hmean : Continuous (fun q : Fin k → Posterior A =>
      Probe.avg B.law fun u => normalizer p (B.request u) * ∏ j, (q j).val (B.request u j)) :=
    continuous_finsetSum _ fun u _ => continuous_const.mul (continuous_const.mul (hprod u))
  exact Real.continuous_mul_log.comp hmean

def packetPrice (B : Packet A U k) (p : A → ℝ) (Γ : Channel A) : ℝ :=
  ∫ q, packetTest B p q ∂(ProbabilityMeasure.pi fun _ : Fin k => Γ).val

theorem packetPrice_continuous (B : Packet A U k) (p : A → ℝ) :
    Continuous (packetPrice B p) := by
  let g : (Fin k → Posterior A) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨packetTest B p, packetTest_continuous B p⟩
  have h : Continuous (fun Γ : Channel A => ProbabilityMeasure.pi (fun _ : Fin k => Γ)) :=
    ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id)
  apply continuous_iff_continuousAt.mpr
  intro Γ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.continuousAt) g

theorem iid_uniform_eq [Nonempty I] :
    Probe.iid (uniform I) (Fin k) = uniform (Fin k → I) := by
  classical
  suffices h : (Probe.iid (uniform I) (Fin k)).w = (uniform (Fin k → I)).w by
    cases e₁ : Probe.iid (uniform I) (Fin k)
    cases e₂ : uniform (Fin k → I)
    rw [e₁, e₂] at h
    cases h
    rfl
  funext f
  simp [Probe.iid, uniform]

theorem packetPrice_centered [Nonempty I] {p : Probe.Law A}
    (B : Packet A U k) (C : Centered (uniform I) p) :
    packetPrice B p.w (centeredChannel C) =
      B.readCost p.w (fun i => (C.row i).w) := by
  classical
  change ∫ q, packetTest B p.w q ∂Measure.pi (fun _ : Fin k =>
    atoms (uniform I) (fun i => (⟨(C.row i).w, (C.row i).nonneg, (C.row i).total⟩ : Posterior A))) = _
  rw [pi_atoms, atoms_read, iid_uniform_eq]
  rfl

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.centeredChannel_calibrated
#print axioms Response.ERLower.ReportFixed.packetPrice_continuous
#print axioms Response.ERLower.ReportFixed.packetPrice_centered

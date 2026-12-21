module

public import SATReversePortCountablePrices
@[expose] public section

/-! Recover the symbol-wise generative equation from the single weak
fixed point equality of measures and the actual posterior property. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.SATModel.EnergyBridge Set Filter
namespace Response.SATModel.ReverseReport.BayesProof

variable {d : ℕ} {Γ : SignedReports d}

def Unconditional (Γ : SignedReports d) (s : Bool) (f : PortReader d) : Prop :=
  (3 * ENNReal.ofReal Boundary.density) • (Γ s : Measure (CompactPosterior (SignedLiteralEdgeReport d))) =
    Measure.sum (fun p : RPort d=>(nativeLiteralWordSides d).law s {p.1} • seatRead Γ s f p)

theorem total_read (s : Bool) (f : PortReader d)
    (hm : ∀ n signs i, Measurable (f n signs i)) (h : PortBayes Γ s f)
    (hu : Unconditional Γ s f) (j : SignedLiteralEdgeReport d)
    {E : Set (CompactPosterior (SignedLiteralEdgeReport d))} (hE : MeasurableSet E) :
    (3 * ENNReal.ofReal Boundary.density) *
      (∫⁻ q in E,(compactPosteriorCoeff j q : ℝ≥0∞) ∂(Γ s : Measure _)) =
      ∑' p : RPort d, (nativeLiteralWordSides d).law s {p.1} *
        (if atPortLabel p=j then seatRead Γ s f p E else 0) := by
  unfold Unconditional at hu
  refine Eq.trans ?_ (mark_read Γ s f hm h j hE)
  rw [← smul_eq_mul,← setLIntegral_smul_measure,hu,← lintegral_indicator hE,
    lintegral_sum_measure]
  apply tsum_congr
  intro p
  rw [lintegral_smul_measure,lintegral_indicator hE,smul_eq_mul]

theorem disintegrate (hΓ : ∀ s j, posteriorBarycentre (Γ s : Measure _) j = signedActualEdgeLaw d {j})
    (s : Bool) (f : PortReader d) (hm : ∀ n signs i, Measurable (f n signs i))
    (h : PortBayes Γ s f) (hu : Unconditional Γ s f)
    (j : SignedLiteralEdgeReport d) (hj : signedActualEdgeLaw d {j}≠0) :
    posteriorPortTilt (Γ s : Measure _) j =
      Measure.sum fun p : RPort d=>
        markContinuation ((nativeLiteralWordSides d).law s) j {p} • seatRead Γ s f p := by
  let W := nativeLiteralWordSides d
  let C : ℝ≥0∞ := 3 * ENNReal.ofReal Boundary.density
  let p := signedActualEdgeLaw d {j}
  have hc : C≠0 := mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr Boundary.density_pos).ne'
  have hct : C≠∞ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hP : wordSocketLaw (W.law s) {j}=C*p := by
    rw [W.same s]
    change realSignedSocketIntensity d {j}=_
    rw [realSignedSocketIntensity,_root_.smul_apply,smul_eq_mul]
  have h0 : wordSocketLaw (W.law s) {j}≠0 := hP.trans_ne (mul_ne_zero hc hj)
  ext E hE
  have hmj : Measurable (fun q=>(compactPosteriorCoeff j q : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp (compactPosteriorCoeff j).continuous.measurable
  rw [posteriorPortTilt,hΓ s j,withDensity_apply _ hE,Measure.sum_apply _ hE]
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const'' _ hmj.aemeasurable]
  let J := (∫⁻ q in E,(compactPosteriorCoeff j q : ℝ≥0∞) ∂(Γ s : Measure _))
  change J*p⁻¹=_
  have hJ : J*p⁻¹ = (C*J)*(C*p)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl hc) (Or.inl hct)]
    calc
      _ = C*C⁻¹*(J*p⁻¹) := by rw [ENNReal.mul_inv_cancel hc hct,one_mul]
      _ = _ := by ac_rfl
  rw [hJ,show C*J=_ from total_read s f hm h hu j hE,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro q
  rw [_root_.smul_apply,smul_eq_mul,markContinuation_mass _ j h0 q,hP]
  by_cases he : atPortLabel q=j
  · simp only [he,ite_true,div_eq_mul_inv]
    ac_rfl
  · simp [he]

#print axioms disintegrate
end Response.SATModel.ReverseReport.BayesProof

module

public import SATEnergyPortSum
public import SATEnergyPortableTest
@[expose] public section

noncomputable section
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction
open Filter Finset MeasureTheory Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.PortHead
open BayesProof
set_option maxHeartbeats 75000
set_option Elab.async false
variable {d : ℕ} {Γ : SignedReports d} (s : Bool)

theorem univ_mass : (∑' p : RPort d, (nativeLiteralWordSides d).law s {p.1}) =
    3 * ENNReal.ofReal Boundary.density := by
  let W := nativeLiteralWordSides d
  let Z := atWordPortLaw (W.law s)
  have hz : Z Set.univ = W.ports Set.univ := by
    rw [← W.same s,← atWordPort_map]
    rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,Set.preimage_univ]
  have he : W.ports Set.univ = 3 * ENNReal.ofReal Boundary.density := by
    let _ : IsProbabilityMeasure (signedActualEdgeLaw d) :=
      (Measure.isProbabilityMeasure_map_iff (signedActualEdgeReport_measurable d).aemeasurable).2 inferInstance
    change realSignedSocketIntensity d Set.univ = _
    rw [realSignedSocketIntensity,_root_.smul_apply,smul_eq_mul,measure_univ,mul_one]
  have hh : (∑' p : RPort d, Z {p}) = Z Set.univ := by
    simpa using (lintegral_countable' (μ:=Z) (fun _ => 1)).symm
  refine Eq.trans ?_ (hh.trans (hz.trans he))
  apply tsum_congr
  intro p
  exact (atWordPort_singleton (W.law s) p).symm

theorem seat_mass (hΓ : Prior Γ) (p : RPort d) :
    ((nativeLiteralWordSides d).law s {p.1} • seatRead Γ s (bayesReader Γ s) p) Set.univ =
      (nativeLiteralWordSides d).law s {p.1} := by
  rcases p with ⟨⟨n,w⟩,i⟩
  rw [_root_.smul_apply,smul_eq_mul,seatRead,
    Measure.map_apply (bayesReader_meas _ _ _ _ _) MeasurableSet.univ,Set.preimage_univ]
  have h := charged_read hΓ s (publicSigns s ⟨n,w⟩) i w (g:=fun _ => 1)
    measurable_const MeasurableSet.univ
  simp only [Measure.restrict_univ,mul_one,lintegral_const,one_mul,density_mass hΓ] at h
  simpa only [wordRate,ite_true] using h

theorem total_mass (hΓ : Prior Γ) :
    outLaw Γ s Set.univ = 3 * ENNReal.ofReal Boundary.density := by
  rw [outLaw,Measure.sum_apply _ MeasurableSet.univ]
  exact (tsum_congr (seat_mass s hΓ)).trans (univ_mass s)

def testBound (Γ : SignedReports d) (s : Bool) (g : ReadTest d) :=
  3 * Boundary.density * (∫ q,g q ∂(Γ s : Measure _))

theorem le_of_all_finite (hΓ : Prior Γ) (g : ReadTest d) (hn : ∀ x, 0 ≤ g x)
    (h : ∀ U : Finset Name, (∑ z ∈ U,full s z Γ g) ≤ testBound Γ s g) :
    (∫ q,g q ∂outLaw Γ s) ≤ testBound Γ s g := by
  let : IsFiniteMeasure (outLaw Γ s) :=
    ⟨(total_mass s hΓ).trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)⟩
  have h0 : 0 ≤ testBound Γ s g := by simpa using h ∅
  apply (ENNReal.ofReal_le_ofReal_iff h0).mp
  rw [ofReal_integral_eq_lintegral_ofReal
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall hn),total_sum s hΓ g hn]
  rw [(_root_.tsum_eq_iSup_sum (α := ENNReal))]
  apply iSup_le
  intro U
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => full_nn s z Γ g hn)]
  exact ENNReal.ofReal_le_ofReal (h U)

#print axioms total_mass
#print axioms le_of_all_finite
end Response.SATModel.ReverseReport.PortHead

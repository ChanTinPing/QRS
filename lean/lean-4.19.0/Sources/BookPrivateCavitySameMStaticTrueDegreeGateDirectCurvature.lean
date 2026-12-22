module

public import BookPrivateCavitySameMStaticTrueDegreeGateDirectCoefficientBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal Topology
noncomputable section

def degreeGateDirectSync (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (s : ℝ) (τ : Offer) : ℝ→ℝ :=
  degreeGateMean (degreeGateDirectPay T d e p s)
    (Finset.univ.filter fun q : ↥(degreeGateDirectRoster T d e p)=>q.1.2=τ).toList ∅

def degreeGateDirectCurv (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (s : ℝ) (τ : Offer) : ℝ→ℝ :=
  degreeGateCurv (degreeGateDirectPay T d e p s)
    (Finset.univ.filter fun q : ↥(degreeGateDirectRoster T d e p)=>q.1.2=τ).toList ∅

theorem degree_gate_direct_mean_eq_gated_mass (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (s : ℝ) (τ : Offer) (a : ℝ≥0∞) [ha : Fact (a≤1)] :
    degreeGateDirectSync T d e p s τ a.toReal =
      ((degreeGateEdgeCatalog T).gatedMass (degreeGateFixedTypeClock τ a) d e p s).toReal := by
  let G := degreeGateDirectRoster T d e p
  let K := degreeGateEdgeCatalog T
  let J := degreeGateCatalogRosterEquiv T d e p
  let μ := degreeGateFixedTypeClock τ a
  let E : Set (↥G→ℝ) := {x | degreeGateDirectSurvives T d e p (degreeGateDirectTapeExtend T d e p x) s}
  have hE : MeasurableSet E := degree_gate_measurable_direct_survives T d e p _ _ measurable_const
    (degree_gate_measurable_direct_tape_extend T d e p)
  let A := Finset.univ.filter fun q : ↥G=>q.1.2=τ
  have hQ : ∀ i : ↥G, μ i.1.2=degreeGateZeroClock (if i∈A then a else 0) := by
    intro i
    simp [μ,degreeGateFixedTypeClock,A]
  have hf : Measurable (fun x : ↥G→ℝ=>degreeGateTruth (x∈E)) :=
    (measurable_const : Measurable (fun _ : ↥G→ℝ=>(1:ℝ))).indicator hE
  have hA := degree_gate_integral_finite_bern A a ha.out
    (fun x=>degreeGateTruth (x∈E)) hf 1
    (fun x=>by rw [abs_of_nonneg (degree_gate_truth_bounds _).1]; exact (degree_gate_truth_bounds _).2)
  change (∫ x,E.indicator (fun _=>(1:ℝ)) x ∂(Measure.pi fun i : ↥G=>
      degreeGateZeroClock (if i∈A then a else 0)))=degreeGateDirectSync T d e p s τ a.toReal at hA
  have hJ := (integral_indicator_one (μ:=Measure.pi fun i : ↥G=>
    degreeGateZeroClock (if i∈A then a else 0)) hE).symm.trans hA
  rw [←hJ,Measure.real_def]
  simp_rw [←hQ]
  let F (x : K.PrivateTape d e p) (q : ↥G) := K.flattenGatedTape d e p x (J.symm q)
  have hF := degree_gate_direct_tape_measure T d e p μ
  rw [←hF.measure_preimage hE.nullMeasurableSet]
  change ((K.gatedTapeLaw μ d e p) (F ⁻¹' E)).toReal =
    ((K.gatedTapeLaw μ d e p) {x | K.gatedSurvives d e p s x}).toReal
  apply congrArg ENNReal.toReal
  congr 1
  ext x
  apply degree_gate_direct_private_tape_eq T d e p _ s x
  intro q
  change degreeGateDirectTapeExtend T d e p (F x) (J q).1=_
  rw [degreeGateDirectTapeExtend,dite_eq_left (J q).2]
  change K.flattenGatedTape d e p x (J.symm (J q))=_
  rw [Equiv.symm_apply_apply]

theorem degree_gate_direct_sync_eq_physical (u v : ℕ) (s₀ : Offer)
    (T : Finset Offer) (d : ℕ) (τ : Offer) :
    Set.EqOn (degreeGateDirectSync T d (canonicalEdge u v) none 1 τ)
      (degreeGateSyncPay (degreeGateCoverStart u v s₀) T (0,1) (fun _=>true) τ d)
      (Set.Icc 0 1) := by
  intro a ha
  let b := ENNReal.ofReal a
  let : Fact (b≤1) := ⟨by dsimp [b]; simpa using ENNReal.ofReal_le_ofReal ha.2⟩
  have hB : b.toReal=a := ENNReal.toReal_ofReal ha.1
  rw [←hB,degree_gate_direct_mean_eq_gated_mass,degree_gate_sync_pay_eq_private_tape]
  rfl

theorem degree_gate_direct_curv_eq_physical (u v : ℕ) (s₀ : Offer)
    (T : Finset Offer) (d : ℕ) (τ : Offer) :
    Set.EqOn (degreeGateDirectCurv T d (canonicalEdge u v) none 1 τ)
      (degreeGateSyncCurv (degreeGateCoverStart u v s₀) T (0,1) (fun _=>true) τ d)
      (Set.Icc 0 1) := by
  let e := canonicalEdge u v
  let s := degreeGateCoverStart u v s₀
  let L := (Finset.univ.filter fun q : ↥(degreeGateDirectRoster T d e none)=>q.1.2=τ).toList
  let R := (degreeGateSameType (degreeGateLayers T s d) τ).toList
  let f := degreeGateDirectPay T d e none 1
  let g := fun S=>degreeGateFiniteRootPruned s T (0,1) (fun _=>true) S d
  have hPay := degree_gate_direct_sync_eq_physical u v s₀ T d τ
  have hSlope : Set.EqOn (degreeGateSlope f L ∅) (degreeGateSlope g R ∅) (Set.Ioo 0 1) := by
    intro a ha
    have hE : degreeGateMean f L ∅ =ᶠ[𝓝 a] degreeGateMean g R ∅ := by
      filter_upwards [Ioo_mem_nhds ha.1 ha.2] with b hb
      exact hPay ⟨hb.1.le,hb.2.le⟩
    have hF := degree_gate_mean_hasDerivAt f L ∅ a
    have hG := degree_gate_mean_hasDerivAt g R ∅ a
    exact (hF.congr_of_eventuallyEq hE.symm).unique hG
  have hCurv : Set.EqOn (degreeGateCurv f L ∅) (degreeGateCurv g R ∅) (Set.Ioo 0 1) := by
    intro a ha
    have hE : degreeGateSlope f L ∅ =ᶠ[𝓝 a] degreeGateSlope g R ∅ := by
      filter_upwards [Ioo_mem_nhds ha.1 ha.2] with b hb
      exact hSlope hb
    have hF := degree_gate_slope_hasDerivAt f L ∅ a
    have hG := degree_gate_slope_hasDerivAt g R ∅ a
    exact (hF.congr_of_eventuallyEq hE.symm).unique hG
  rw [←closure_Ioo (zero_ne_one)]
  exact hCurv.closure (degree_gate_curv_continuous f L ∅) (degree_gate_curv_continuous g R ∅)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

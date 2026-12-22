module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostScheduleArithmetic
public import BookPrivateCavitySameMStaticTrueDegreeGateHostTrueScale
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalEnergyBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalDriftBudget
public import TerminalDegreeNativePredictorGridExtension
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 800000 in
theorem degree_gate_actual_schedule_physical {a : ℝ} (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop,∀ r : ℕ,∀ base : Offer,∀ C : ℝ,1≤C →
    let H := lowerCommonSteps N
    let T := physicalCompleteOffers N
    let G := physicalCompleteGraph N
    let A := degreeGateStrongPrefix N r a
    let E := nativeDegreeGridEarly N
    let p := sharedBFLp N
    let h := sharedBFLD N
    let q := fun i=>(√(h i))⁻¹
    let L := nativeDegreeGridStripe N
    let ζ := fun i=>L/(√(N:ℝ)*p i)
    let f := fun g=>terminalVectorEnergy (lateDegreePredictor N g (lateDegreeRootPay N base g))
    (∀ i<H,∀ g,A i g → ∀ t∈liveProposals T g,
      (∑ e∈g.toFinset,|degreeGatePhysicalRootPay clockMeasure e.1 e.2 base T (removeOffer g t)-
        degreeGatePhysicalRootPay clockMeasure e.1 e.2 base T g|)≤C*q i) →
    (∀ i<H,∀ g,A i g → ∀ e∈g.toFinset,
      |degreeGatePhysicalRawDrift N g base e|≤C*q i*(if i<E then 1 else ζ i)) →
    (∀ i<H,(E ≤ i) → guardedHostMean T A (fun g=>∑ e∈g.toFinset,|degreeGatePhysicalRawDrift N g base e|) i 0 G
      ≤C*q i*(N:ℝ)^2*(p i)^2*(h i)^2) →
    guardedHostMean T A f H 0 G≤nativeDegreeGridBudget N (100*C^2) := by
  filter_upwards [degree_gate_true_prefix_scale ha,eventually_ge_atTop (12:ℕ)] with N hScale hN
  intro r base C hC H T G A E p h q L ζ f hJump hRaw hMean
  let B := 100*C^2
  let b := fun i=>nativeDegreeGridDriftExtended N i B
  let M := fun i=>nativeDegreeGridNoise N i B
  let F := degreeGateCenteredInventoryScore N base
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hC0 : 0<C := zero_lt_one.trans_le hC
  have hB : 0<B := by dsimp [B]; positivity
  have hL : 0<L := by unfold L nativeDegreeGridStripe bflSignedWeight; positivity
  have hLabels (i : ℕ) (g : Graph) (hg : A i g) :=
    (complete_accepted_geometry hg.1.1.1.2.1).2.2
  have hSort (i : ℕ) (g : Graph) (hg : A i g) (e : Edge) (he : e∈g) :
      canonicalEdge e.1 e.2=e := by
    have hh := (hLabels i g hg e he).1
    change (min e.1 e.2,max e.1 e.2)=e
    rw [min_eq_left hh.le,max_eq_right hh.le]
  have hpEq (i : ℕ) : degreeAuxMass N i/degreeAuxMass N 0=p i := by
    unfold p sharedBFLp bflNoiseDensity degreeAuxMass; simp
  have hhEq (i : ℕ) : wheelCutDensity N (lowerCommonM₀ N) i=h i := by
    rw [degree_gate_density_physical_prefix,hpEq]; rfl
  have hFloor (i : ℕ) (g : Graph) (hg : A i g) :
      (N:ℝ)^2*p i*h i/18≤((liveProposals T g).card:ℝ) := by
    have hx := (hScale r i g hg).2.2.1
    rwa [hpEq,hhEq] at hx
  have hCap (i : ℕ) (g : Graph) (hg : A i g) (v : Fin N) :
      ((degreeGateVertexInventory g.toFinset v.val).card:ℝ)≤3*(N:ℝ)*p i := by
    have hx := (hScale r i g hg).2.2.2 v
    rwa [hpEq] at hx
  have hStep (i : ℕ) (hi : i<H) (g : Graph) (hg : A i g) (t : Offer) (ht : t∈liveProposals T g) :
      degreeGateVectorSq (degreeGatePhysicalPredictorStep F i g t)≤M i := by
    have hNum := degree_gate_physical_schedule_numbers (N:ℝ) (p i) C L hN0 (native_degree_grid_p_pos hN hi.le) hC hL
    exact (degree_gate_actual_centered_predictor_step_sq N base g i t (hSort i g hg) (C*q i)
      (by unfold q; positivity) (hJump i hi g hg t ht)).trans hNum.1
  have hDrift (i : ℕ) (hi : i<H) :
      guardedHostMean T A (fun g=>degreeGateVectorSq (degreeGateMeanStep
        (liveProposals T g) (degreeGatePhysicalPredictorStep F i g))) i 0 G≤(b i)^2 := by
    have hp := native_degree_grid_p_pos hN hi.le
    have hh : 0<h i := by unfold h sharedBFLD; positivity
    have hDiv : 0<(N:ℝ)^2*p i*h i/18 := by positivity
    have hD : 0≤3*(N:ℝ)*p i := by positivity
    have hQ0 : 0≤C*q i := by unfold q; positivity
    have hZ0 : 0≤C*q i*ζ i := by unfold q ζ; positivity
    have hNum := degree_gate_physical_schedule_numbers (N:ℝ) (p i) C L hN0 hp hC hL
    unfold b nativeDegreeGridDriftExtended
    rw [ite_eq_left hi,nativeDegreeGridDrift]
    by_cases he : i<E
    · rw [ite_eq_left he]
      exact (degree_gate_actual_centered_early_drift N i base A (C*q i) (3*(N:ℝ)*p i)
        ((N:ℝ)^2*p i*h i/18) hQ0 hD hDiv (hSort i) (hFloor i) (hCap i)
        (fun g hg e he' => by simpa only [ite_eq_left he,mul_one] using hRaw i hi g hg e he')).trans hNum.2.1
    · rw [ite_eq_right he]
      exact (degree_gate_actual_centered_late_drift N i base A (C*q i*ζ i) (C*q i*(N:ℝ)^2*(p i)^2*(h i)^2)
        (3*(N:ℝ)*p i) ((N:ℝ)^2*p i*h i/18) hZ0 hD hDiv (hSort i) (hFloor i) (hCap i)
        (fun g hg e he' => by simpa only [ite_eq_right he] using hRaw i hi g hg e he') (hMean i hi (le_of_not_gt he))).trans hNum.2.2
  have hBudget := degree_gate_strong_prefix_actual_energy_budget N r hN a ha base b M
    (native_degree_grid_drift_extended_pos hN B hB) (fun i _=>native_degree_grid_noise_nonneg _ _ _ hB.le)
    hStep hDrift
  dsimp only [b,M] at hBudget
  rw [native_degree_grid_drift_extended_sum] at hBudget
  exact hBudget

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

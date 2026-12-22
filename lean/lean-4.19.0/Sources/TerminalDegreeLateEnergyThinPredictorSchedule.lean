module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostSchedulePhysical
public import TerminalDegreeLateEnergyThinPredictorScale
public import TerminalDegreeLateEnergyThinPredictorGrid
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

theorem degree_gate_thin_strong_prefix_actual_energy_budget (N r : ℕ) (hN : 12≤N)
    (hLive : ∀ i g,degreeGateThinStrongPrefix N r i g → (liveProposals (physicalCompleteOffers N) g).Nonempty)
    (base : Offer) (b M : ℕ→ℝ) (hb : ∀ i,0<b i) :
    let T := physicalCompleteOffers N
    let H := JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta N
    let G := physicalCompleteGraph N
    let P := degreeGateThinStrongPrefix N r
    let pay := fun g=>terminalVectorEnergy (lateDegreePredictor N g (lateDegreeRootPay N base g))
    let F := degreeGateCenteredInventoryScore N base
    (∀ i<H,0≤M i) →
    (∀ i<H,∀ g,P i g→∀ u∈liveProposals T g,
      degreeGateVectorSq (degreeGatePhysicalPredictorStep F i g u)≤M i) →
    (∀ i<H,guardedHostMean T P (fun g=>degreeGateVectorSq
      (degreeGateMeanStep (liveProposals T g) (degreeGatePhysicalPredictorStep F i g))) i 0 G≤(b i)^2) →
    guardedHostMean T P pay H 0 G≤3*((∑ i∈range H,M i)+(∑ i∈range H,b i)^2) := by
  intro T H G P pay F hM hStep hDrift
  have hEq (i : ℕ) (g : Graph) (h : P i g) : pay g=degreeGateVectorSq (F g) := by
    have hG := (complete_accepted_geometry h.1.1.2.1).2.2
    have hFun := funext (degree_gate_late_actual_predictor_inventory N g base hG (hLive i g h))
    unfold pay F degreeGateCenteredInventoryScore
    rw [degree_gate_vertex_energy_is_late_energy]
    exact congrArg terminalVectorEnergy hFun
  by_cases h0 : P 0 G
  · have hInit : degreeGateVectorSq (F G)=0 := (hEq 0 G h0).symm.trans
      (degree_gate_actual_initial_energy_zero N (by omega) base)
    let Q := fun i g=>P i g ∧ (liveProposals T g).Nonempty
    have hQ (j : ℕ) (_ : j≤H) (g : Graph) : P j g ↔ Q j g :=
      ⟨fun h=>⟨h,hLive j g h⟩,And.left⟩
    have hE := degree_gate_guarded_prefix_congr T P Q pay (fun g=>degreeGateVectorSq (F g)) H H 0 G
      (by simp) hQ (fun g hg=>hEq H g (by simpa using hg))
    have hBudget := degree_gate_guarded_predictor_energy_window_budget T P F b M hb H hM hStep G
    rw [hE]
    refine hBudget.trans ?_
    rw [hInit,zero_add]
    let W := ∑ i∈range H,b i
    have hD : (∑ i∈range H,guardedHostMean T Q (fun g=>degreeGateVectorSq (degreeGateMeanStep
        (liveProposals T g) (degreeGatePhysicalPredictorStep F i g))) i 0 G/b i)≤W := by
      apply sum_le_sum
      intro i hi
      have hlt := mem_range.mp hi
      apply (div_le_iff₀ (hb i)).mpr
      let f := fun g=>degreeGateVectorSq (degreeGateMeanStep
        (liveProposals T g) (degreeGatePhysicalPredictorStep F i g))
      change guardedHostMean T Q f i 0 G≤b i*b i
      have heq := degree_gate_guarded_prefix_congr T P Q f f H i 0 G (by omega) hQ (fun _ _=>rfl)
      rw [←heq,←pow_two]
      exact hDrift i hlt
    have hW : 0≤W := sum_nonneg (fun i _=>(hb i).le)
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      ((mul_le_mul_of_nonneg_left hD hW).trans_eq (by ring)) _) (by norm_num)
  · have hZero : guardedHostMean T P pay H 0 G=0 := by cases H <;> simp [guardedHostMean,h0]
    rw [hZero]
    exact mul_nonneg (by norm_num) (add_nonneg (sum_nonneg fun i hi=>hM i (mem_range.mp hi)) (sq_nonneg _))

set_option maxHeartbeats 800000 in
theorem degree_gate_thin_actual_schedule_physical :
    ∀ᶠ N : ℕ in atTop,∀ r : ℕ,∀ base : Offer,∀ C : ℝ,1≤C →
    let H := JSP960.BookSingleSurvival.IntegerCut.actualCut lateDegreeThinEta N
    let T := physicalCompleteOffers N
    let G := physicalCompleteGraph N
    let A := degreeGateThinStrongPrefix N r
    let E := nativeDegreeGridEarly N
    let p := sharedBFLp N
    let h := sharedBFLD N
    let q := fun i=>(√(h i))⁻¹
    let L := thinDegreeGridStripe N
    let ζ := fun i=>L/(√(N:ℝ)*p i)
    let f := fun g=>terminalVectorEnergy (lateDegreePredictor N g (lateDegreeRootPay N base g))
    (∀ i<H,∀ g,A i g → ∀ t∈liveProposals T g,
      (∑ e∈g.toFinset,|degreeGatePhysicalRootPay clockMeasure e.1 e.2 base T (removeOffer g t)-
        degreeGatePhysicalRootPay clockMeasure e.1 e.2 base T g|)≤C*q i) →
    (∀ i<H,∀ g,A i g → ∀ e∈g.toFinset,
      |degreeGatePhysicalRawDrift N g base e|≤C*q i*(if i<E then 1 else ζ i)) →
    (∀ i<H,(E ≤ i) → guardedHostMean T A (fun g=>∑ e∈g.toFinset,|degreeGatePhysicalRawDrift N g base e|) i 0 G
      ≤C*q i*(N:ℝ)^2*(p i)^2*(h i)^2) →
    guardedHostMean T A f H 0 G≤thinDegreeGridBudget N (100*C^2) := by
  filter_upwards [degree_gate_thin_true_prefix_scale,eventually_ge_atTop (12:ℕ)] with N hScale hN
  intro r base C hC H T G A E p h q L ζ f hJump hRaw hMean
  let B := 100*C^2
  let b := fun i=>thinDegreeGridDriftExtended N i B
  let M := fun i=>nativeDegreeGridNoise N i B
  let F := degreeGateCenteredInventoryScore N base
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hC0 : 0<C := zero_lt_one.trans_le hC
  have hB : 0<B := by dsimp [B]; positivity
  have hL : 0<L := by unfold L thinDegreeGridStripe bflSignedWeight; positivity
  have hLabels (i : ℕ) (g : Graph) (hg : A i g) :=
    (complete_accepted_geometry hg.1.1.2.1).2.2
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
    have hNum := degree_gate_physical_schedule_numbers (N:ℝ) (p i) C L hN0 (thin_degree_grid_p_pos hN hi.le) hC hL
    exact (degree_gate_actual_centered_predictor_step_sq N base g i t (hSort i g hg) (C*q i)
      (by unfold q; positivity) (hJump i hi g hg t ht)).trans hNum.1
  have hDrift (i : ℕ) (hi : i<H) :
      guardedHostMean T A (fun g=>degreeGateVectorSq (degreeGateMeanStep
        (liveProposals T g) (degreeGatePhysicalPredictorStep F i g))) i 0 G≤(b i)^2 := by
    have hp := thin_degree_grid_p_pos hN hi.le
    have hh : 0<h i := by unfold h sharedBFLD; positivity
    have hDiv : 0<(N:ℝ)^2*p i*h i/18 := by positivity
    have hD : 0≤3*(N:ℝ)*p i := by positivity
    have hQ0 : 0≤C*q i := by unfold q; positivity
    have hZ0 : 0≤C*q i*ζ i := by unfold q ζ; positivity
    have hNum := degree_gate_physical_schedule_numbers (N:ℝ) (p i) C L hN0 hp hC hL
    unfold b thinDegreeGridDriftExtended
    rw [ite_eq_left hi,thinDegreeGridDrift]
    by_cases he : i<E
    · rw [ite_eq_left he]
      exact (degree_gate_actual_centered_early_drift N i base A (C*q i) (3*(N:ℝ)*p i)
        ((N:ℝ)^2*p i*h i/18) hQ0 hD hDiv (hSort i) (hFloor i) (hCap i)
        (fun g hg e he' => by simpa only [ite_eq_left he,mul_one] using hRaw i hi g hg e he')).trans hNum.2.1
    · rw [ite_eq_right he]
      exact (degree_gate_actual_centered_late_drift N i base A (C*q i*ζ i) (C*q i*(N:ℝ)^2*(p i)^2*(h i)^2)
        (3*(N:ℝ)*p i) ((N:ℝ)^2*p i*h i/18) hZ0 hD hDiv (hSort i) (hFloor i) (hCap i)
        (fun g hg e he' => by simpa only [ite_eq_right he] using hRaw i hi g hg e he') (hMean i hi (le_of_not_gt he))).trans hNum.2.2
  have hLive (i : ℕ) (g : Graph) (hg : A i g) : (liveProposals T g).Nonempty := by
    have hs := hScale r i g hg
    have hlo := hs.2.2.1
    have hp0 := hs.1
    have hh0 := hs.2.1
    apply card_pos.mp
    have hp : 0<((liveProposals T g).card:ℝ) :=
      (show (0:ℝ)<(N:ℝ)^2*(degreeAuxMass N i/degreeAuxMass N 0)*
        wheelCutDensity N (lowerCommonM₀ N) i/18 from by positivity).trans_le hlo
    exact_mod_cast hp
  have hBudget := degree_gate_thin_strong_prefix_actual_energy_budget N r hN hLive base b M
    (thin_degree_grid_drift_extended_pos hN B hB) (fun i _=>thin_degree_grid_noise_nonneg _ _ _ hB.le)
    hStep hDrift
  dsimp only [b,M] at hBudget
  rw [thin_degree_grid_drift_extended_sum] at hBudget
  exact hBudget

#print axioms degree_gate_thin_actual_schedule_physical
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

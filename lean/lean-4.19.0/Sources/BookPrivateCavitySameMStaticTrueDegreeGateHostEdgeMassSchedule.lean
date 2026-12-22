module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostEdgeMassArithmetic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 800000 in
theorem degree_gate_actual_edge_mass_schedule {a : ℝ} (ha : 0<a) :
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
    let f := fun g=>(degreeGateEdgeMassCentered N base g ())^2
    (∀ i<H,∀ g,A i g → ∀ t∈liveProposals T g,
      (∑ e∈g.toFinset,|degreeGatePhysicalRootPay clockMeasure e.1 e.2 base T (removeOffer g t)-
        degreeGatePhysicalRootPay clockMeasure e.1 e.2 base T g|)≤C*q i) →
    (∀ i<H,∀ g,A i g → ∀ e∈g.toFinset,
      |degreeGatePhysicalRawDrift N g base e|≤C*q i*(if i<E then 1 else ζ i)) →
    (∀ i<H,(E ≤ i) → guardedHostMean T A (fun g=>∑ e∈g.toFinset,|degreeGatePhysicalRawDrift N g base e|) i 0 G
      ≤C*q i*(N:ℝ)^2*(p i)^2*(h i)^2) →
    guardedHostMean T A f H 0 G≤3*((∑ i∈range H,nativeDegreeGridNoise N i (100*C^2)) +
      (N:ℝ)*(∑ i∈range H,nativeDegreeGridDrift N i (100*C^2))^2) := by
  filter_upwards [degree_gate_true_prefix_scale ha,eventually_ge_atTop (12:ℕ)] with N hScale hN
  intro r base C hC H T G A E p h q L ζ f hJump hRaw hMean
  let B := 100*C^2
  let b := fun i=>√(N:ℝ)*nativeDegreeGridDriftExtended N i B
  let M := fun i=>nativeDegreeGridNoise N i B
  let F := degreeGateEdgeMassCentered N base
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
  have hCard (i : ℕ) (g : Graph) (hg : A i g) :
      ((g.toFinset.card:ℕ):ℝ)≤(N:ℝ)*(3*(N:ℝ)*p i) := by
    obtain ⟨_,hMass,_,_,_,_⟩ := t4_actual_good_rows N hN a i g hg.1
    have hi : i≤H := hg.1.1.1.1
    have hp := native_degree_grid_p_pos hN hi
    have hM : (degreeAuxMass N 0) = (N.choose 2:ℝ) := by simp [degreeAuxMass]
    have hM0 : 0<degreeAuxMass N 0 := by
      rw [hM,Nat.cast_choose_two]
      have hh : (2:ℝ)≤N := by exact_mod_cast (show 2≤N by omega)
      exact div_pos (mul_pos hN0 (by linarith only [hh])) (by norm_num)
    have hEq : ((g.toFinset.card:ℕ):ℝ)=degreeAuxMass N i := by
      rw [hMass,lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
      simp [degreeAuxMass]
    rw [hEq]
    have hA : degreeAuxMass N 0≤(N:ℝ)*(3*(N:ℝ)) := by
      rw [hM,Nat.cast_choose_two]
      nlinarith only [hN0,sq_nonneg (N:ℝ)]
    calc
      _ = degreeAuxMass N 0*p i := by rw [←hpEq,mul_comm,div_mul_cancel₀ _ hM0.ne']
      _ ≤ _ := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right hA hp.le
  have hStep (i : ℕ) (hi : i<H) (g : Graph) (hg : A i g) (t : Offer) (ht : t∈liveProposals T g) :
      degreeGateVectorSq (degreeGatePhysicalPredictorStep F i g t)≤M i := by
    have hNum := degree_gate_edge_mass_schedule_arithmetic (N:ℝ) (p i) C L hN0 (native_degree_grid_p_pos hN hi.le) hC hL
    rw [degree_gate_one_dimensional_energy,degree_gate_edge_mass_jump N base g i t (hSort i g hg)]
    refine (sq_le_sq.mpr ?_).trans hNum.1
    change _ ≤ |C*q i|
    rw [abs_of_nonneg (show 0≤C*q i by dsimp [q]; positivity)]
    exact (abs_sum_le_sum_abs _ _).trans (hJump i hi g hg t ht)
  have hDrift (i : ℕ) (hi : i<H) :
      guardedHostMean T A (fun g=>degreeGateVectorSq (degreeGateMeanStep
        (liveProposals T g) (degreeGatePhysicalPredictorStep F i g))) i 0 G≤(b i)^2 := by
    have hp := native_degree_grid_p_pos hN hi.le
    have hh : 0<h i := by unfold h sharedBFLD; positivity
    have hDiv : 0<(N:ℝ)^2*p i*h i/18 := by positivity
    have hD : 0≤(N:ℝ)*(3*(N:ℝ)*p i) := by positivity
    have hQ0 : 0≤C*q i := by unfold q; positivity
    have hZ0 : 0≤C*q i*ζ i := by unfold q ζ; positivity
    have hNum := degree_gate_edge_mass_schedule_arithmetic (N:ℝ) (p i) C L hN0 hp hC hL
    unfold b nativeDegreeGridDriftExtended
    rw [ite_eq_left hi,nativeDegreeGridDrift]
    by_cases he : i<E
    · rw [ite_eq_left he]
      let V := (((N:ℝ)*(3*(N:ℝ)*p i))*(C*q i)/((N:ℝ)^2*p i*h i/18))^2
      refine (degree_gate_guarded_mean_mono_terminal T A _ (fun _=>V)
        i 0 G (fun g hg=>?_)).trans ((degree_gate_guarded_mean_const_le _ _ _ (sq_nonneg _) _ _ _).trans hNum.2.1)
      have hg' : A i g := by simpa using hg
      have H := degree_gate_edge_mass_mean_le N i base g (C*q i) _ _ hQ0 hDiv
        (hSort i g hg') (hCard i g hg') (hFloor i g hg')
        (fun e he' => by simpa only [ite_eq_left he,mul_one] using hRaw i hi g hg' e he')
      rw [degree_gate_one_dimensional_energy]
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg (div_nonneg (mul_nonneg hD hQ0) hDiv.le)] using H.1)
    · rw [ite_eq_right he]
      exact (degree_gate_edge_mass_drift_guarded N i base A (C*q i*ζ i) _
        (C*q i*(N:ℝ)^2*(p i)^2*(h i)^2) _ hZ0 hD hDiv (hSort i) (hCard i) (hFloor i)
        (fun g hg e he' => by simpa only [ite_eq_right he] using hRaw i hi g hg e he')
        (hMean i hi (le_of_not_gt he))).trans hNum.2.2
  have hLive (i : ℕ) (g : Graph) (hg : A i g) :=
    degree_gate_t4_good_nonempty N hN a ha i g hg.1
  let Q := fun i g=>A i g ∧ (liveProposals T g).Nonempty
  have hAQ (i : ℕ) (_ : i≤H) (g : Graph) : A i g↔Q i g := ⟨fun hg=>⟨hg,hLive i g hg⟩,And.left⟩
  have h0 : degreeGateVectorSq (F G)=0 := by simp [F,G,degree_gate_one_dimensional_energy,degreeGateEdgeMassCentered]
  have hb (i : ℕ) : 0<b i := mul_pos (sqrt_pos.mpr hN0) (native_degree_grid_drift_extended_pos hN B hB i)
  have hBudget := degree_gate_guarded_predictor_energy_window_budget T A F b M hb H
    (fun i _=>native_degree_grid_noise_nonneg N i B hB.le) hStep G
  dsimp only at hBudget
  rw [h0,zero_add] at hBudget
  let W := ∑ i∈range H,b i
  have hD : (∑ i∈range H,guardedHostMean T Q (fun g=>degreeGateVectorSq (degreeGateMeanStep
      (liveProposals T g) (degreeGatePhysicalPredictorStep F i g))) i 0 G/b i)≤W := by
    apply sum_le_sum
    intro i hi
    have hlt := mem_range.mp hi
    apply (div_le_iff₀ (hb i)).mpr
    let f := fun g=>degreeGateVectorSq (degreeGateMeanStep (liveProposals T g)
      (degreeGatePhysicalPredictorStep F i g))
    change guardedHostMean T Q f i 0 G≤b i*b i
    have heq := degree_gate_guarded_prefix_congr T A Q f f H i 0 G (by omega) hAQ (fun _ _=>rfl)
    rw [←heq,←pow_two]
    exact hDrift i hlt
  have hW : 0≤W := sum_nonneg (fun i _=>(hb i).le)
  have he := degree_gate_guarded_prefix_congr T A Q f (fun g=>degreeGateVectorSq (F g))
    H H 0 G (by simp) hAQ (fun _ _=>(degree_gate_one_dimensional_energy _).symm)
  have hTotal : W^2=(N:ℝ)*(∑ i∈range H,nativeDegreeGridDrift N i B)^2 := by
    dsimp only [W,b]
    rw [←mul_sum,native_degree_grid_drift_extended_sum,mul_pow,sq_sqrt hN0.le]
  rw [he]
  refine hBudget.trans ?_
  change 3*((∑ i∈range H,M i)+W*_)≤_
  rw [←hTotal]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    ((mul_le_mul_of_nonneg_left hD hW).trans_eq (by ring)) _) (by norm_num)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

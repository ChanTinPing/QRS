module

public import TerminalDegreeNativePredictorRootCalibration
public import TerminalDegreeNativePredictorInitialScalars
public import BookPrivateCavitySameMStaticTrueDegreeGateHostInverseRootModel
@[expose] public section

/-! The uncentered true-prefix predictor starts within o(n^(4/3))
of the nominal number of terminal edges, with a smaller explicit exponent. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1800000 in
theorem native_degree_initial_mass_error_sharp {a v : ℝ}
    (ha : 0<a) (haγ : a<canonicalBFLGamma) (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ base : Offer,
      |degreeGateEdgeMassScore N base (physicalCompleteGraph N)-
        (N:ℝ)*nativeDegreeScale N/2|≤(N:ℝ)^(9/8:ℝ) := by
  let κ := 1/(canonicalBFLM:ℝ)-canonicalBFLGamma
  let w := bflSignedWeight canonicalBFLM 1 0
  have hκ : 0≤κ := by norm_num [κ,canonicalBFLM,canonicalBFLGamma]
  let b := 1/8-3*v-κ
  have hb : 0<b := by
    norm_num [canonicalBFLM,canonicalBFLGamma] at hvε
    dsimp [b,κ]; norm_num [canonicalBFLM,canonicalBFLGamma]; linarith
  have hA : a/4≤2*sharedCutEta := by
    have hh : a≤2*sharedCutEta :=
      haγ.le.trans (by norm_num [canonicalBFLGamma,canonicalBFLM,sharedCutEta])
    linarith only [hh,ha]
  obtain ⟨r,hr⟩ := degree_gate_complete_initial_strong ha haγ
  have hnCast : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hTail := ((tendsto_rpow_neg_atTop hb).comp hnCast).const_mul (1000*w+1)
  rw [mul_zero] at hTail
  have hTail' := hTail.eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hr, degree_gate_moving_actual_baseline ha hv hA,
    native_moving_stripe_jet_feasible v hv hvε,hTail',eventually_ge_atTop (12:ℕ)] with N hg hBase hFeas hSmall hN
  intro base
  let n := (N:ℝ)
  let g := physicalCompleteGraph N
  let A := physicalCompleteOffers N
  let h := wheelCutDensity N (lowerCommonM₀ N) 0
  let ζ := nativeDegreeMovingStripe N 0
  let X := n^v
  let T := liveProposals A g
  let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
  let C := physicalCatalog g T hw
  let R := degreeGateNormHorizon h
  have hin : 0≤lowerCommonSteps N := Nat.zero_le _
  obtain ⟨hP,hD,hH⟩ := degree_gate_initial_density_exact N hN
  have h1 : 1≤n := by unfold n; exact_mod_cast (show 1≤N by omega)
  have hn0 : 0<n := zero_lt_one.trans_le h1
  have hnP : 0<h := by simpa only [h,hH] using hn0
  have hnC (e : Edge) (he : e∈g) : canonicalEdge e.1 e.2=e := by
    have ht := (completeInitial_mem N e.1 e.2).mp he
    cases e
    simp [canonicalEdge,min_eq_left ht.1.le,max_eq_right ht.1.le]
  obtain ⟨_,hX,hInv,_,hz,hR,hzLarge,hzSmall,_⟩ := hFeas 0 hin
  change 1≤X at hX
  change ζ≤1 at hz
  change 2200*X^3*ζ≤1 at hzLarge
  have hz' : 0≤ζ := by
    have H : 1/h≤ζ := by simpa only [h,hH,hD,ζ] using hInv
    exact (one_div_pos.mpr hnP).le.trans H
  have hXB : 500*X^3*ζ≤1 := by nlinarith only [hzLarge,mul_nonneg (pow_nonneg (show 0≤X by linarith only [hX]) 3) hz']
  obtain ⟨t,ht⟩ := degree_gate_t4_good_nonempty N hN a ha 0 g hg.1
  let τ : CutFace T := ⟨t,ht⟩
  obtain ⟨M,hM⟩ := degree_gate_parameter_vector_limit C τ
  have hBase' := hBase r 0 g hg X ζ hX
    (by simpa only [R,h,hH,hD] using hR) le_rfl hz le_rfl
    (by simpa only [h,hH,hD,ζ] using hInv) hzSmall τ M hM
  have hRoot := degree_gate_physical_root_pay_close_of_log A g base
    (completeInitial_nodup N) hnC h (500*X^3*ζ) hnP hXB τ M hM
    (fun s hs e=>(hBase' s hs.1.le hs.2 0 (by norm_num)).1 s ⟨hs.1.le,le_rfl⟩ e)
  have hZ : ζ=w*(n^κ/√n) := by
    unfold ζ nativeDegreeMovingStripe
    rw [degree_gate_moving_stripe_factor N canonicalBFLM 0 canonicalBFLGamma (by omega)
      (native_degree_grid_p_pos hN hin),hD]
  have hQ : Real.exp (-R)≤(√n)⁻¹ := by
    have hh := degree_gate_model_q_le_inverse_sqrt hn0
    simpa only [degreeGateModelQ,mul_one,R,h,hH,degreeGateNormHorizon] using hh
  let M₀ := (N.choose 2:ℝ)
  have hCard : (g.toFinset.card:ℝ)=M₀ := by
    unfold g M₀ physicalCompleteGraph
    rw [Finset.toList_toFinset,physicalCompleteEdges_card]
  have hM0 : M₀≤n^2 := by unfold M₀ n; rw [Nat.cast_choose_two]; nlinarith only [h1]
  have hPow : n^2*(√n)⁻¹*(1000*X^3*ζ)=1000*w*n^(1+3*v+κ) := by
    unfold X
    rw [hZ,←Real.rpow_mul_natCast hn0.le]
    have he : n^2*(√n)⁻¹*(1000*n^(v*(3:ℕ))*(w*(n^κ/√n)))=
        1000*w*n*n^(v*(3:ℕ))*n^κ := by
      have hS := Real.sq_sqrt hn0.le
      field_simp [(Real.sqrt_pos.mpr hn0).ne']
      rw [hS, mul_comm]
    rw [he,show v*(3:ℕ)=3*v by push_cast; ring]
    have H : n*n^(3*v)*n^κ=n^(1+3*v+κ) := by
      rw [Real.rpow_add hn0,Real.rpow_add hn0,Real.rpow_one]
    calc
      _=1000*w*(n*n^(3*v)*n^κ) := by ring
      _=_ := by rw [H]
  have hSum : |degreeGateEdgeMassScore N base g-M₀*degreeGateModelQ h 1|≤
      n^2*(√n)⁻¹*(1000*X^3*ζ) := by
    unfold degreeGateEdgeMassScore
    rw [show M₀*degreeGateModelQ h 1=∑ _∈g.toFinset,degreeGateModelQ h 1 by
      rw [sum_const,nsmul_eq_mul,hCard],←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum hRoot).trans ?_
    rw [sum_const,nsmul_eq_mul,hCard]
    calc
      _≤n^2*Real.exp (-R)*(2*(500*X^3*ζ)) := by
        simpa only [mul_assoc,R] using
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hM0 (Real.exp_nonneg (-R)))
            (show 0≤2*(500*X^3*ζ) by positivity))
      _≤_ := by
        rw [show 2*(500*X^3*ζ)=1000*X^3*ζ by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (sq_nonneg _)) (by positivity)
  have hIdeal : |M₀*degreeGateModelQ h 1-n*nativeDegreeScale N/2|≤n := by
    simpa only [M₀,n,h,hH] using degree_gate_initial_model_mass_close N (by omega)
  have hAdd : |degreeGateEdgeMassScore N base g-n*nativeDegreeScale N/2|≤
      (1000*w+1)*n^(1+3*v+κ) := by
    calc
      _≤|degreeGateEdgeMassScore N base g-M₀*degreeGateModelQ h 1|+
          |M₀*degreeGateModelQ h 1-n*nativeDegreeScale N/2| := by
            rw [←show ((degreeGateEdgeMassScore N base g-M₀*degreeGateModelQ h 1)+
              (M₀*degreeGateModelQ h 1-n*nativeDegreeScale N/2))=
              degreeGateEdgeMassScore N base g-n*nativeDegreeScale N/2 by ring]
            exact abs_add_le _ _
      _≤1000*w*n^(1+3*v+κ)+n := by rw [←hPow]; exact add_le_add hSum hIdeal
      _≤_ := by
        have hh : n≤n^(1+3*v+κ) := by
          rw [←Real.rpow_one n] at *
          simp only [Real.rpow_one] at *
          exact le_of_eq_of_le (Real.rpow_one n).symm
            (Real.rpow_le_rpow_of_exponent_le h1 (by linarith only [hv,hκ]))
        linarith only [hh]
  refine hAdd.trans ?_
  change (1000*w+1)*n^(-b)≤1 at hSmall
  have hm := mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hn0.le (9/8))
  rw [mul_assoc,←Real.rpow_add hn0,show -b+9/8=1+3*v+κ by unfold b; ring,one_mul] at hm
  exact hm

#print axioms native_degree_initial_mass_error_sharp
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy


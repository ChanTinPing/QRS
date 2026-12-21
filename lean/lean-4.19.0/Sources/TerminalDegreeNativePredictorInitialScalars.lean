module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostStrongPrefixGuard
public import BookPrivateCavitySameMStaticTrueDegreeGateHostEdgeMass
public import TerminalDegreeNativeMovingStripeFeasible
public import TerminalDegreeActualPolynomial
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.TerminalDegreeAdaptive
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 700000 in
theorem degree_gate_complete_initial_strong {a : ℝ} (ha : 0<a) (haγ : a<canonicalBFLGamma) :
    ∃ r : ℕ,∀ᶠ N : ℕ in atTop, degreeGateStrongPrefix N r a 0 (physicalCompleteGraph N) := by
  let c := a/12
  have hc : 0<c := by dsimp [c]; linarith
  have hca : 6*c≤a := by dsimp [c]; linarith
  have haη : a≤2*sharedCutEta := haγ.le.trans (by norm_num [canonicalBFLGamma,canonicalBFLM,sharedCutEta])
  have hcm : 6*c≤1/2 := hca.trans (haη.trans (by norm_num [sharedCutEta]))
  obtain ⟨r,hr⟩ := degree_gate_strong_prefix_base_loss hc hca (hca.trans haη) hcm 1 (by norm_num)
  refine ⟨r,?_⟩
  filter_upwards [hr,t4_eventually_cut_gate ha haγ 1 (by norm_num),eventually_ge_atTop (12:ℕ)] with N hL hB hN
  let T := physicalCompleteOffers N
  let G := physicalCompleteGraph N
  let H := lowerCommonSteps N
  let P := actualRankLaw T
  let A := actualRankGate T H G (t4ActualGood N a)
  let D := actualRankGate T H G (degreeGateStrongPrefix N r a)
  change prob P (fun u=>A u && !D u)≤_ at hL
  change prob P (fun u=>!A u)≤_ at hB
  by_contra hG
  have hD (z : ActualRank T) : D z=false := by
    unfold D actualRankGate
    apply decide_eq_false
    cases H <;> simp [traceGood,G,hG]
  have hUnion : prob P A + prob P (fun z=>!A z)=1 := by
    unfold prob
    rw [←sum_add_distrib]
    simp_rw [←mul_add]
    calc
      _=∑ z∈P.outcomes,P.weight z := by
        apply sum_congr rfl
        intro z _
        cases hz : A z <;> simp [bit,hz]
      _=1 := P.total
  simp only [hD,Bool.not_false,Bool.and_true] at hL
  have hN' : (12:ℝ)≤N := by exact_mod_cast hN
  have hInv : (N:ℝ)^(-(1:ℝ))≤(1:ℝ)/12 := by
    rw [Real.rpow_neg (by positivity),Real.rpow_one,one_div]
    exact inv_anti₀ (by norm_num) hN'
  linarith only [hUnion,hL,hB,hInv]

theorem degree_gate_initial_density_exact (N : ℕ) (hN : 12≤N) :
    sharedBFLp N 0=1 ∧ sharedBFLD N 0=(N:ℝ) ∧
      wheelCutDensity N (lowerCommonM₀ N) 0=(N:ℝ) := by
  have hC : ((N.choose 2:ℕ):ℝ)≠0 := by
    exact_mod_cast (Nat.choose_pos (by omega : 2≤N)).ne'
  have hp : sharedBFLp N 0=1 := by
    unfold sharedBFLp bflNoiseDensity
    simpa using div_self hC
  have hd : sharedBFLD N 0=(N:ℝ) := by simp [sharedBFLD,hp]
  exact ⟨hp,hd,by rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]; exact hd⟩

theorem degree_gate_initial_model_mass_close (N : ℕ) (hn : 1≤N) :
    |((N.choose 2:ℕ):ℝ)*degreeGateModelQ N 1-(N:ℝ)*nativeDegreeScale N/2|≤(N:ℝ) := by
  let n := (N:ℝ)
  let b := nativeDegreeScale N
  let d := √(1+2*n)
  have h1 : 1≤n := by unfold n; exact_mod_cast hn
  have hn0 : 0<n := by linarith only [h1]
  have hd0 : 0<d := Real.sqrt_pos.mpr (by linarith only [h1])
  have hdd : d^2=1+2*n := Real.sq_sqrt (by linarith only [h1])
  have hb0 : 0≤b := Real.sqrt_nonneg _
  have hbb : b^2=n/2 := Real.sq_sqrt (by positivity)
  have hd1 : 1≤d := by
    apply (sq_le_sq₀ zero_le_one hd0.le).mp
    rw [hdd]; linarith only [h1]
  have hbd : (b*d)^2=n^2+n/2 := by rw [mul_pow,hbb,hdd]; ring
  have hBounds : n≤b*d ∧ b*d≤n+1 := by
    refine ⟨(sq_le_sq₀ hn0.le (mul_nonneg hb0 hd0.le)).mp ?_,
      (sq_le_sq₀ (mul_nonneg hb0 hd0.le) (by linarith only [h1])).mp ?_⟩ <;>
      rw [hbd] <;> nlinarith only [h1]
  have hQu : degreeGateModelQ N 1=d⁻¹ := by
    unfold degreeGateModelQ d
    rw [mul_one,Real.exp_neg]
    congr 1
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by linarith only [h1])]
    congr 1; ring
  rw [hQu,Nat.cast_choose_two]
  change |n*(n-1)/2*d⁻¹-n*b/2|≤n
  have hFrac : n*(n-1)/2*d⁻¹-n*b/2=n/2*((n-1-b*d)/d) := by
    field_simp [hd0.ne']; ring
  rw [hFrac,abs_mul,abs_div (n-1-b*d) d,abs_of_pos hd0,abs_of_nonneg (by positivity : 0≤n/2),
    abs_of_nonpos (by linarith only [hBounds.1] : n-1-b*d≤0)]
  have hR : -(n-1-b*d)/d≤2 := (div_le_iff₀ hd0).mpr (by linarith only [hd1,hBounds.2])
  nlinarith only [mul_le_mul_of_nonneg_left hR (by positivity : 0≤n/2)]

#print axioms degree_gate_complete_initial_strong
#print axioms degree_gate_initial_model_mass_close
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy


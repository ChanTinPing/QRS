module

public import TerminalDegreeLateEnergyThinSameMPrefixDensity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CriticalQuery.FixedSample
open JSP960.BookSingleSurvival.GlobalRankLaw JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
noncomputable section

theorem native_c4_predicted_density_nonneg (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) (hn : 2≤n) :
    0≤nativeC4PrefixPredictedDensity n r := by
  let T := physicalCompleteOffers n
  let G := host (physicalCompleteGraph n) (nativeC4OriginalPrefix n r)
  have hEq : nativeTerminalEdgeMassMean n T G =
      mean (suffixLaw T G) (fun w=>nativeTerminalEdgeMassScore n (suffixTerminal T G w)) :=
    exact_suffix_edge_mass_functional n T G id
  have h : 0≤nativeTerminalEdgeMassMean n T G := by
    rw [hEq]
    unfold mean
    exact sum_nonneg fun w hw=>mul_nonneg ((suffixLaw T G).weight_nonneg w hw) (by unfold nativeTerminalEdgeMassScore; positivity)
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  unfold nativeC4PrefixPredictedDensity
  exact div_nonneg (mul_nonneg (by norm_num) h) (mul_nonneg (by linarith) (by linarith))

theorem native_C4_prefix_pointwise_center_change (W : Type*) [Fintype W] [DecidableEq W]
    (r : ActualRank (physicalCompleteOffers (Fintype.card W+2)))
    (hn : 6≤Fintype.card W+2) (hD : degreeEnergyNativeWindowBad (Fintype.card W+2) r=false)
    {ε : ℝ} (hε1 : ε≤1) :
    let n := Fintype.card W+2
    let A := nativeC4ObservedRoot n r
    let p := observedDensity A
    let q := nativeC4PrefixPredictedDensity n r
    |p-q|<ε/(n:ℝ) →
      (0≤q ∧ q≤3*(n:ℝ)^(-1/2:ℝ)) ∧
      |signedC4 (centeredAdjacency A p)-signedC4 (centeredAdjacency A q)|<32*ε*(n:ℝ)^(3/2:ℝ) := by
  classical
  intro n A p q hpq
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  let d := Real.sqrt (n:ℝ)
  have hd0 : 0<d := Real.sqrt_pos.mpr hn0
  have hd : d^2=n := Real.sq_sqrt hn0.le
  have hd1 : 1≤d := (Real.le_sqrt (by norm_num) hn0.le).mpr (by simpa using hn1)
  have hRoot : (n:ℝ)^(-1/2:ℝ)=d⁻¹ := by
    rw [show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hn0.le,←Real.sqrt_eq_rpow]
  have hp : 0≤p ∧ p≤2*d⁻¹ := by
    have h := native_C4_carrier_scale_good W hn r hD
    exact ⟨h.1,(h.2.1.trans_eq (by rw [hRoot]))⟩
  have hq0 : 0≤q := native_c4_predicted_density_nonneg n r (by omega)
  have hq : q≤3*d⁻¹ := by
    have hInv : ε/(n:ℝ)≤d⁻¹ := by
      rw [←hd]
      apply (div_le_iff₀ (pow_pos hd0 2)).mpr
      rw [pow_two,←mul_assoc,inv_mul_cancel₀ hd0.ne',one_mul]
      exact hε1.trans hd1
    have h := (abs_lt.mp hpq).1
    linarith only [hInv,h,hp.2]
  have hRows (u : Fin n) : observedDegree A u≤(143/200:ℝ)*d := by
    let e := staticCarrierRelabel W
    have hMask : (physicalStaticRankCarrier W r).1=fun x y=>A (e x) (e y) := physical_rank_carrier_c4_mask W r
    have h := (degree_energy_carrier_window W r hD (e.symm u)).2
    rw [hMask] at h
    have hSum : observedDegree (fun x y=>A (e x) (e y)) (e.symm u)=observedDegree A u := by
      unfold observedDegree
      simp only [e.apply_symm_apply]
      exact Fintype.sum_equiv e _ _ fun _=>rfl
    rw [hSum] at h
    simpa [d,n,Fintype.card_sum] using h
  have hAll (u : Fin n) : observedDegree A u+(Fintype.card (Fin n):ℝ)*max p q≤4*d := by
    rw [Fintype.card_fin]
    have hMax : max p q≤3*d⁻¹ := max_le (hp.2.trans (by linarith only [inv_nonneg.mpr hd0.le])) hq
    have hh := mul_le_mul_of_nonneg_left hMax hn0.le
    have hh' : (n:ℝ)*(3*d⁻¹)=3*d := by rw [←hd]; field_simp; ring
    rw [hh'] at hh
    linarith only [hh,hRows u,hd0]
  have hN := c4_center_lipschitz A p q (4*d) hp.1 hq0 (by positivity) hAll
  rw [Fintype.card_fin] at hN
  refine ⟨⟨hq0,by rwa [hRoot]⟩,hN.trans_lt ?_⟩
  have hPow : d^3=(n:ℝ)^(3/2:ℝ) := by
    dsimp [d]
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hn0.le]
    norm_num
  apply (mul_lt_mul_of_pos_right hpq (by positivity : 0<(n:ℝ)*(4*d)^3/2)).trans_eq
  rw [←hPow]
  field_simp
  ring

#print axioms native_C4_prefix_pointwise_center_change
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

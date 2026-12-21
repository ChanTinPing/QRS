module

public import CriticalQueryActualLateNativeMarkerAsymptotic
@[expose] public section

/-! The population energy appears only quadratically in the marker
polynomial; unlike cap/codegree it does not incur the fixed high
template power. This separates the available population-energy exponent
from the (potentially very large) choice of finite mixing depth. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset
open scoped Topology
noncomputable section

set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 2000000 in
theorem native_marker_pop_energy_dilate (B C E : ℝ) (s depth radius : ℕ)
    (hB : 0≤B) (hC : 0≤C) (hE : 1≤E) :
    nativeMarkerScale B C E s depth radius≤nativeMarkerScale B C 1 s depth radius*E^2 := by
  have hE0 : 0≤E := zero_le_one.trans hE
  have hEE : E≤E^2 := by nlinarith only [mul_le_mul_of_nonneg_right hE hE0]
  have hE2 : 1≤E^2 := hE.trans hEE
  have hOnce (c : ℝ) (hc : 0≤c) : c≤c*E^2 := by
    have h := mul_le_mul_of_nonneg_left hE2 hc
    simpa only [mul_one] using h
  unfold nativeMarkerScale
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  fin_cases i
  · change (1 : ℝ)≤(1 : ℝ)*E^2
    exact hOnce _ (by norm_num)
  · change (C : ℝ)≤(C : ℝ)*E^2
    exact hOnce _ (by exact hC)
  · change ((s:ℝ)+1 : ℝ)≤((s:ℝ)+1 : ℝ)*E^2
    exact hOnce _ (by positivity)
  · change (2 : ℝ)≤(2 : ℝ)*E^2
    exact hOnce _ (by norm_num)
  · change (2*C*B : ℝ)≤(2*C*B : ℝ)*E^2
    exact hOnce _ (by positivity)
  · change (2*nativeMarkerDepthConstant s*B : ℝ)≤(2*nativeMarkerDepthConstant s*B : ℝ)*E^2
    exact hOnce _ (by unfold nativeMarkerDepthConstant; positivity)
  · change (4*B : ℝ)≤(4*B : ℝ)*E^2
    exact hOnce _ (by positivity)
  · change (4*B^2 : ℝ)≤(4*B^2 : ℝ)*E^2
    exact hOnce _ (by positivity)
  · change (B+1 : ℝ)≤(B+1 : ℝ)*E^2
    exact hOnce _ (by positivity)
  · change oneOrdinalScoreFactor s*E≤oneOrdinalScoreFactor s*1*E^2
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left hEE (by unfold oneOrdinalScoreFactor; positivity)
  · let X := 16*B*(B+1)*((2*s+1:ℕ):ℝ)+27
    have h0 : 0≤X := by unfold X; positivity
    change X+24*E+4*E^2≤(X+24*1+4*(1:ℝ)^2)*E^2
    nlinarith only [hOnce X h0,mul_le_mul_of_nonneg_left hEE (show (0:ℝ)≤24 by norm_num)]
  · change (8*B+2 : ℝ)≤(8*B+2 : ℝ)*E^2
    exact hOnce _ (by positivity)
  · change (C*(C+2)^radius : ℝ)≤(C*(C+2)^radius : ℝ)*E^2
    exact hOnce _ (by positivity)
  · change (C*(C+2)^depth : ℝ)≤(C*(C+2)^depth : ℝ)*E^2
    exact hOnce _ (by positivity)

set_option maxHeartbeats 1700000 in
theorem native_exact_marker_budget_independent_population
    (a : ℝ) (ha : (2/3:ℝ)≤a) (ha' : a<4/5) (s depth radius : ℕ) :
    let ε := (4-5*a)/16
    let τ := (4-5*a)/4
    ∃ σ : ℝ,0<σ ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
      ∀ W : FixedRawHostWindow (terminalSampleHost n z),
      ∀ K U J : ℕ,∀ E δ : ℝ,
      let G := terminalSampleHost n z
      let R := √(n:ℝ)
      let D := FixedRawHostWindow.mean G
      let q := D/((n:ℝ)-1)
      let β := ((W.cap*U:ℕ):ℝ)*W.B/D
      1≤E → 0≤δ → δ≤1/√R →
      R/2≤D → D≤R → (W.Δ:ℝ)≤2*R → W.K=K →
      (euclid (fun x=>degreeReal G x-D))^2≤E^2*R^3 →
      (W.B:ℝ)≤(n:ℝ)^σ → (W.cap:ℝ)≤(n:ℝ)^σ → E≤R^(ε/16) →
      (K:ℝ)≤R^a → (U:ℝ)≤R^(a/2+ε) → (J:ℝ)≤R^(2*a-1+ε) →
      canonicalFullMarkerBudget G W K U J s depth radius q δ β≤6*R^(-τ) := by
  dsimp only
  let ε := (4-5*a)/16
  let τ := (4-5*a)/4
  have hε : 0<ε := by unfold ε; linarith
  have hGap : 5*a/2-2+4*ε≤ -τ := by unfold ε τ; linarith
  obtain ⟨σ,hσ,hPol⟩ := native_marker_tiny_powers s depth radius (ε/4) (by positivity)
  refine ⟨σ,hσ,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ),hPol] with n hn hPol
  intro z W K U J E δ
  intro hE hδ0 hδ hDL hDU hΔ hK hEnergy hB hCap hEA hT hU hJ
  let G := terminalSampleHost n z
  let R := √(n:ℝ)
  let D := FixedRawHostWindow.mean G
  let q := D/((n:ℝ)-1)
  let β := ((W.cap*U:ℕ):ℝ)*W.B/D
  let M := nativeMarkerScale W.B W.cap E s depth radius
  let M₀ := nativeMarkerScale W.B W.cap 1 s depth radius
  have hn4 : (4:ℝ)≤n := by exact_mod_cast hn
  have hN0 : 0<(n:ℝ) := by linarith
  have hR : 2≤R := by
    have hh := Real.sqrt_le_sqrt hn4
    have hs : Real.sqrt (4:ℝ)=2 := by convert Real.sqrt_sq (show (0:ℝ)≤2 by norm_num) using 1; norm_num
    rwa [hs] at hh
  have hR0 : 0<R := by linarith
  have hN : (Fintype.card (Fin n):ℝ)=R^2 := by
    rw [Fintype.card_fin]
    exact (Real.sq_sqrt hN0.le).symm
  have hRH : 1≤R := by linarith
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hBudget := native_exact_marker_budget_from_population_energy G W R E δ K U J s depth radius
    hR hE hδ0 hδ hN hDL hDU hΔ hK hEnergy
  have hM : M≤M₀*E^2 := native_marker_pop_energy_dilate _ _ _ s depth radius (Nat.cast_nonneg _) (Nat.cast_nonneg _) hE
  have hM0 : 0≤M := zero_le_one.trans (native_marker_scale_covers W.B W.cap E s depth radius
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (zero_le_one.trans hE) 0)
  have hM₀ : 100*M₀^4≤R^(ε/2) := by
    have hh := hPol W.B W.cap 1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num)
      hB hCap (Real.one_le_rpow (by linarith) hσ.le)
    have hp : R^(ε/2)=(n:ℝ)^(ε/4) := by
      unfold R
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hN0.le]
      congr 1; ring
    exact hh.trans_eq hp.symm
  have hEP : E^8≤R^(ε/2) := by
    have hh := pow_le_pow_left₀ (zero_le_one.trans hE) hEA 8
    rw [←Real.rpow_mul_natCast hR0.le] at hh
    exact hh.trans_eq (by congr 1; push_cast; ring)
  have hScale : 100*M^4≤R^ε := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hM 4) (show 0≤(100:ℝ) by norm_num)
    refine h.trans ?_
    have ht := mul_le_mul hM₀ hEP (pow_nonneg (zero_le_one.trans hE) 8)
      (Real.rpow_nonneg hR0.le _)
    calc
      _= (100*M₀^4)*E^8 := by ring
      _≤R^(ε/2)*R^(ε/2) := ht
      _=_ := by rw [←Real.rpow_add hR0]; congr 1; ring
  have hP := late_surplus_macro_power_upper R K U J (100*M^4) a ε hRH ha hε.le
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) hT hU hJ hScale
  have hFinal := hP.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hRH hGap) (by norm_num : (0:ℝ)≤6))
  simpa only [Fintype.card_fin] using hBudget.trans hFinal

#print axioms native_exact_marker_budget_independent_population
end
end JSP960.CriticalQuery.FixedSample

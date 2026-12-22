module

public import TrueFourCycleEffectiveProxyForecastNativeScale
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Set Finset Filter
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

theorem effective_proxy_forecast_actual_private_rows {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g : Graph,
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      ∀ base : Offer,
      let A := nativePrefixGradientField n g base
      (∀ i j,A i j∈Set.Icc (0:ℝ) 1) ∧
      (∀ i,(∑ j,A i j)≤6*√(n:ℝ)) := by
  classical
  filter_upwards [prefix_root_pay_uniform_of_native_guard ha haε hv hvε,
    native_moving_stripe_jet_feasible v hv hvε,
    eventually_ge_atTop (12:ℕ)] with n hPay hFeas hn
  intro r g hg base A
  let i := lowerCommonSteps n
  let N := (n:ℝ)
  let p := sharedBFLp n i
  let h := sharedBFLD n i
  let m := degreeGateModelQ h 1
  let X := (n:ℝ)^v
  let ζ := nativeDegreeMovingStripe n i
  have hi : i≤lowerCommonSteps n := le_rfl
  have hn1 : 1≤N := by unfold N; exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<N := zero_lt_one.trans_le hn1
  have hp : 0<p := native_degree_grid_p_pos hn hi
  obtain ⟨hh,_,_,hz,_,_,hSmall,_,_⟩ := hFeas i hi
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hζ : 0≤ζ := (one_div_pos.mpr (Real.sqrt_pos.mpr hh0)).le.trans hz
  have hm : 0 < m := by unfold m degreeGateModelQ; positivity
  have hSmall' : 1000*X^3*ζ≤1 := by
    have H : 0≤X^3*ζ := by positivity
    nlinarith only [hSmall,H]
  have hmD : m*√h≤1 := by
    have H := degree_gate_model_q_le_inverse_sqrt hh0
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hh0)).mp (by simpa [one_div] using H)
  have hNp : √N*√h=N*p := by
    have hEq : h=N*p^2 := rfl
    rw [hEq,Real.sqrt_mul hn0.le,Real.sqrt_sq hp.le,←mul_assoc,Real.mul_self_sqrt hn0.le]
  have hNQ : m*(N*p)≤√N := by
    rw [←hNp]
    calc
      _ = √N*(m*√h) := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hmD (Real.sqrt_nonneg N)
  obtain ⟨hND,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hC : Canonical g := fun e he=>(hGeo e he).1
  have hV : ∀ e∈g,e.2<n := fun e he=>(hGeo e he).2
  have hdeg (u : Fin n) : (degree g u.val:ℝ)≤3*N*p := by
    have hB : |(degree g u.val:ℝ)-N*p|≤
        2*(n:ℝ)^(-canonicalBFLError)*(N*p) :=
      (lt_of_not_ge (fun H=>hg.1.1.2.2 ⟨u.val,mem_range.mpr u.isLt,hi,H⟩)).le
    have hx' : (n:ℝ)^(-canonicalBFLError)≤1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1
        (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    nlinarith only [(abs_le.mp hB).2,mul_le_mul_of_nonneg_right hx'
      (show 0≤N*p by positivity)]
  have hLive := degree_gate_t4_good_nonempty n hn a ha i g hg.1
  have hSmallA (u w : Fin n) : A u w≤(2*m)*prefixAdjacency g u w := by
    by_cases hu : u=w
    · simp [A,nativePrefixGradientField,prefixAdjacency,hu]
    by_cases he : canonicalEdge u.val w.val∈g
    · let e := canonicalEdge u.val w.val
      have H := (abs_le.mp (hPay r i g hg base e (List.mem_toFinset.mpr he))).2
      have H' : (degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers n) g)-m≤m :=
        H.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hSmall' hm.le)
      have HB : A u w≤2*m := by
        unfold A nativePrefixGradientField
        rw [ite_eq_right hu]
        linarith only [H']
      simpa [prefixAdjacency,hu,he] using HB
    · have he' : canonicalEdge (canonicalEdge u.val w.val).1 (canonicalEdge u.val w.val).2∉g := by
        simpa [canonicalEdge] using he
      simp [A,nativePrefixGradientField,hu,he,degreeGatePhysicalRootPay,he',prefixAdjacency]
  refine ⟨?_,?_⟩
  · intro u w
    by_cases h : u=w
    · simp [A,nativePrefixGradientField,h]
    have H := late_degree_rootPay_range n base g u w
    unfold A nativePrefixGradientField
    rw [ite_eq_right h,effective_proxy_forecast_canonical_rootPay n g base hLive]
    exact H
  · intro u
    calc
      _ ≤ ∑ w,(2*m)*prefixAdjacency g u w := sum_le_sum fun w _=>hSmallA u w
      _ = (2*m)*(degree g u.val:ℝ) := by rw [←mul_sum,prefixAdjacency_row g hND hC hV u]
      _ ≤ 6*√N := by
        refine (mul_le_mul_of_nonneg_left (hdeg u) (by positivity)).trans ?_
        nlinarith only [hNQ]

end
end JSP960.TrueFourCycle

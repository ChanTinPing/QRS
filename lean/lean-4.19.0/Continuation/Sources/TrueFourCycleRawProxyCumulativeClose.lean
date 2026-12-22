module

-- Unverified source: terminal physical-time comparison (18) from raw budgets.
public import TrueFourCycleRawProxyGrowthBudget
public import TrueFourCycleRawProxyIntegratedRight
public import TrueFourCycleRawProxyHistoryClosed
@[expose] public section

/-! This is the actual→proxy cumulative comparison, distinct from
the signed proxy→private semigroup. The weighted W-curves have the
weight fixed at the output time. They need not have joint regularity. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

theorem raw_proxy_cumulative_close (X E E₀ Q W : ℝ→ℝ) (V : ℝ→ℝ→ℝ)
    (hX : Continuous X) (hE : Continuous E) (hE₀ : Continuous E₀)
    (hQ : Continuous Q) (hW : Continuous W) (hV : ∀ u,Continuous (V u))
    (hX₀ : X 0=0) (hXnon : ∀ u∈Icc (0:ℝ) 1,0≤X u)
    (hEnon : ∀ u∈Icc (0:ℝ) 1,0≤E u) (hE₀non : ∀ u∈Icc (0:ℝ) 1,0≤E₀ u)
    (hQunit : ∀ u∈Icc (0:ℝ) 1,Q u∈Icc (0:ℝ) 1)
    {D b : ℝ} (hD : 0≤D) (hb : b∈Icc (0:ℝ) 1)
    (hAll : ∀ u∈Icc (0:ℝ) 1,
      W u≤2*E u+20*b*D*X u+6*(∫ s in (0:ℝ)..u,2*D*X s+W s))
    (hFrozen : ∀ u∈Icc (0:ℝ) 1,∀ s∈Icc (0:ℝ) u,
      V u s≤2*E s+10*b*X s+6*(∫ v in (0:ℝ)..s,X v+V u v))
    (hDiff : ∀ u∈Ioo (0:ℝ) 1,∃ d,
      HasDerivWithinAt X d (Ici u) u ∧
      d≤(8*D*Q u^2+11)*X u+21*Q u^2*W u+15*V u u+E₀ u) :
    X 1 ≤ 180072*Real.exp (2000000*(D*rawProxyPrimitive (fun t=>Q t^2) 1+1))*
      (rawProxyPrimitive E 1+rawProxyPrimitive E₀ 1) := by
  let I := rawProxyPrimitive X
  let F := rawProxyPrimitive E
  let Y := fun t=>X t+I t
  let k := fun t=>2000000*(D*Q t^2+1)
  let β := fun t=>72*E t+180000*F t+E₀ t
  have hIc := raw_proxy_primitive_continuous X hX
  have hFc := raw_proxy_primitive_continuous E hE
  have hy : Continuous Y := hX.add hIc
  have hk : Continuous k := by unfold k; fun_prop
  have hβ : Continuous β := by unfold β; fun_prop
  have hI (u : ℝ) : HasDerivAt I (X u) u := intervalIntegral.integral_hasDerivAt_right
    (hX.intervalIntegrable 0 u) hX.aestronglyMeasurable.stronglyMeasurableAtFilter hX.continuousAt
  have hAll' (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      W u≤2*E u+20*b*D*X u+5000*F u+80000*D*I u := by
    have h := raw_proxy_history_closed E X W hE hX hW hEnon hXnon (R:=2*D) hb
      (mul_nonneg (by norm_num : (0:ℝ)≤2) hD) hu (fun t ht=>by
        have h := hAll t ⟨ht.1,ht.2.trans hu.2⟩
        convert h using 1
        ring)
    unfold F I
    convert h using 1
    ring
  have hFrozen' (u : ℝ) (hu : u∈Icc (0:ℝ) 1) :
      V u u≤2*E u+10*b*X u+5000*F u+40000*I u := by
    have h := raw_proxy_history_closed E X (V u) hE hX (hV u) hEnon hXnon hb zero_le_one hu
      (fun t ht=>by simpa only [mul_one,one_mul] using hFrozen u hu t ht)
    simpa only [F,I,mul_one,one_mul] using h
  have hY := raw_proxy_right_integrating_factor Y k β hy hk hβ
    (by simp [Y,I,rawProxyPrimitive,hX₀])
    (fun t _=>by unfold k; positivity)
    (fun t ht=>by
      have hF₀ := raw_proxy_primitive_nonneg E hEnon ht
      have hE₁ := hEnon t ht
      have hE₂ := hE₀non t ht
      unfold β
      linarith only [hF₀,hE₁,hE₂])
    (fun t ht=>by
      obtain ⟨d,hd,hd'⟩ := hDiff t ht
      have hu := Ioo_subset_Icc_self ht
      have hq : Q t^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg _,by
        have h := pow_le_pow_left₀ (hQunit t hu).1 (hQunit t hu).2 2
        simpa only [one_pow] using h⟩
      refine ⟨d+X t,?_,hd.add (hI t).hasDerivWithinAt⟩
      have H := raw_proxy_true_to_ref_growth_scalar hq hD hb.2
        (hXnon t hu) (raw_proxy_primitive_nonneg X hXnon hu)
        (hEnon t hu) (raw_proxy_primitive_nonneg E hEnon hu)
        (hAll' t hu) (hFrozen' t hu) hd'
      unfold k Y β I F
      convert H using 1
      ring)
  have hOne : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hRate : (∫ s in (0:ℝ)..1,k s) = 2000000*(D*rawProxyPrimitive (fun t=>Q t^2) 1+1) := by
    unfold k rawProxyPrimitive
    have hDQ : Continuous (fun t => D*Q t^2) := continuous_const.mul (hQ.pow 2)
    have hAdd := intervalIntegral.integral_add (μ := volume) (hDQ.intervalIntegrable 0 1)
      ((continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul,hAdd,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    norm_num
  have hAmount : (∫ s in (0:ℝ)..1, β s) ≤ 180072*(F 1+rawProxyPrimitive E₀ 1) := by
    have hFb := raw_proxy_double_primitive_unit_le E hE hEnon hOne
    have hAt₁ := raw_proxy_primitive_nonneg E₀ hE₀non hOne
    unfold β
    have hE' : Continuous (fun t => 72*E t) := continuous_const.mul hE
    have hF' : Continuous (fun t => 180000*F t) := continuous_const.mul hFc
    have hBoth := intervalIntegral.integral_add (μ := volume)
      ((hE'.add hF').intervalIntegrable 0 1) (hE₀.intervalIntegrable 0 1)
    have hParts := intervalIntegral.integral_add (μ := volume)
      (hE'.intervalIntegrable 0 1) (hF'.intervalIntegrable 0 1)
    simp only [Pi.add_apply] at hBoth hParts
    rw [hBoth,hParts,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    change 72*F 1+180000*rawProxyPrimitive F 1+rawProxyPrimitive E₀ 1≤_
    linarith only [hFb,hAt₁]
  rw [hRate] at hY
  refine (le_add_of_nonneg_right (raw_proxy_primitive_nonneg X hXnon hOne)).trans
    (hY.trans ((mul_le_mul_of_nonneg_left hAmount (Real.exp_nonneg _)).trans_eq ?_))
  unfold F
  ring

#print axioms raw_proxy_cumulative_close
end
end JSP960.TrueFourCycle

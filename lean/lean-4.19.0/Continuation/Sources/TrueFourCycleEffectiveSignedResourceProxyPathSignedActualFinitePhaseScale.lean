module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualFinitePhase
public import TrueFourCycleEffectiveSignedResourceProxyPathPolylogScale
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 1500000 in
/-- Absorb each fixed-order signed phase polynomial into an
arbitrarily small power. The normalization still pays one D and
one exp(u), uniformly throughout the actual positive window. -/
theorem effective_proxy_signed_actual_finite_phase_scale
    (J₀ K₀ k₀ J₁ K₁ k₁ : ℕ) {v : ℝ} (hv : 0<v) :
    ∀ᶠ n : ℕ in atTop,∀ {D u : ℝ},1≤D→0≤u→
      let X := 1+2*Real.log (n:ℝ)
      let d₀ := k₀+1
      let d₁ := k₁+1
      (n:ℝ)*((32*effectiveProxyEqualSignedLongB n D J₀ k₀*
        (effectiveProxyEqualSignedLongP n K₀+(d₀:ℝ)*X^d₀))*X^(d₀+1)+
      (4*effectiveProxyEqualSignedLongB n D J₁ k₁*
        (effectiveProxyEqualSignedLongP n K₁+(d₁:ℝ)*X^d₁))*X^d₁)*Real.exp u+2*(n:ℝ)^(-1:ℝ)
        ≤(n:ℝ)^(1+v)*D*Real.exp u := by
  let d₀ := k₀+1
  let d₁ := k₁+1
  let V (J d K : ℕ) := J+max K d+d+1
  let P := max (V J₀ d₀ K₀) (V J₁ d₁ K₁)
  let C (J d K : ℕ) : ℝ := (2*(1+(d:ℝ)*10^d)*(2*J+2))*(2*K+2+d)
  let B := 32*C J₀ d₀ K₀+4*C J₁ d₁ K₁
  have hB : 0≤B := by unfold B C;positivity
  filter_upwards [effective_proxy_fixed_polylog_below_small_power (B+2) P hv (by positivity),
    eventually_ge_atTop (1:ℕ)] with n hScale hn
  intro D u hD hu X d₀' d₁'
  let Z := 1+20*Real.log (n:ℝ)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := zero_lt_one.trans_le hn1
  have hLog := Real.log_nonneg hn1
  have hZ : 1≤Z := by unfold Z;linarith
  have hX : 0≤X := by unfold X;linarith
  have hXZ : X≤Z := by unfold X Z;linarith
  have hD₀ : 0≤D := by linarith
  have hMono (x : ℕ) {y : ℕ} (h : x≤y) : Z^x≤Z^y := pow_le_pow_right₀ hZ h
  have hZp (x : ℕ) : 1≤Z^x := one_le_pow₀ hZ
  have hPoly (J K k : ℕ) :
      let d := k+1
      effectiveProxyEqualSignedLongB n D J k*
        (effectiveProxyEqualSignedLongP n K+(d:ℝ)*X^d)*X^(d+1)≤C J d K*D*Z^(V J d K) := by
    intro d
    have hJ₀ : (2*(J:ℝ)*Z^J+2)≤(2*J+2)*Z^J := by
      have h := hZp J
      nlinarith only [h]
    have hK : 2*(K:ℝ)*Z^K+2+(d:ℝ)*X^d≤(2*K+2+d)*Z^(max K d) := by
      have h₁ := mul_le_mul_of_nonneg_left (hMono K (le_max_left K d))
        (show 0≤2*(K:ℝ) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hX hXZ d).trans (hMono d (le_max_right K d)))
        (show 0≤(d:ℝ) by positivity)
      have h₃ := hZp (max K d)
      nlinarith only [h₁,h₂,h₃]
    have hJB : effectiveProxyEqualSignedLongB n D J k≤
        ((2*D)*(1+(d:ℝ)*10^d))*((2*J+2)*Z^J) :=
      mul_le_mul_of_nonneg_left hJ₀ (by positivity)
    have hK' : effectiveProxyEqualSignedLongP n K+(d:ℝ)*X^d≤(2*K+2+d)*Z^(max K d) := hK
    have h₀ := mul_le_mul hJB hK' (by unfold effectiveProxyEqualSignedLongP;positivity) (by positivity)
    have h₁ := mul_le_mul h₀ (pow_le_pow_left₀ hX hXZ (d+1)) (by positivity) (by positivity)
    refine h₁.trans_eq ?_
    unfold C V
    rw [pow_add Z (J+max K d+d) 1,pow_add Z (J+max K d) d,pow_add Z J (max K d),pow_add Z d 1]
    ring
  have hBound₀ := (hPoly J₀ K₀ k₀).trans (mul_le_mul_of_nonneg_left
    (hMono _ (y:=P) (le_max_left _ _)) (show 0≤C J₀ d₀ K₀*D by unfold C;positivity))
  have hBound₁ := (hPoly J₁ K₁ k₁).trans (mul_le_mul_of_nonneg_left
    (hMono _ (y:=P) (le_max_right _ _)) (show 0≤C J₁ d₁ K₁*D by unfold C;positivity))
  have hShrink : (n:ℝ)^(-1:ℝ)≤1 := by
    rw [Real.rpow_neg hn0.le,Real.rpow_one]
    exact inv_le_one_of_one_le₀ hn1
  have hP := hZp P
  have hU := Real.one_le_exp hu
  have hHead : 1≤(n:ℝ)*D*Real.exp u := by
    have h := mul_le_mul hn1 hD zero_le_one hn0.le
    simpa only [one_mul] using mul_le_mul h hU zero_le_one (show 0≤(n:ℝ)*D by positivity)
  have hLast : 1≤(n:ℝ)*D*Real.exp u*Z^P :=
    by simpa only [one_mul] using mul_le_mul hHead hP zero_le_one (by positivity : 0≤(n:ℝ)*D*Real.exp u)
  have hPhase := mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hBound₀ (by norm_num : (0:ℝ)≤32))
      (mul_le_mul_of_nonneg_left hBound₁ (by norm_num : (0:ℝ)≤4)))
    (show 0≤(n:ℝ)*Real.exp u by positivity)
  have hPhase' :
      (n:ℝ)*((32*effectiveProxyEqualSignedLongB n D J₀ k₀*
          (effectiveProxyEqualSignedLongP n K₀+(d₀':ℝ)*X^d₀'))*X^(d₀'+1)+
          (4*effectiveProxyEqualSignedLongB n D J₁ k₁*
          (effectiveProxyEqualSignedLongP n K₁+(d₁':ℝ)*X^d₁'))*X^d₁')*Real.exp u≤
        (n:ℝ)*D*Real.exp u*(B*Z^P) := by
    have hN : 0≤X := hX
    have hBen : 0≤effectiveProxyEqualSignedLongB n D J₀ k₀*
      (effectiveProxyEqualSignedLongP n K₀+(d₀':ℝ)*X^d₀') := by
        unfold effectiveProxyEqualSignedLongB effectiveProxyEqualSignedLongP
        positivity
    have hBen' : 0≤effectiveProxyEqualSignedLongB n D J₁ k₁*
      (effectiveProxyEqualSignedLongP n K₁+(d₁':ℝ)*X^d₁') := by
        unfold effectiveProxyEqualSignedLongB effectiveProxyEqualSignedLongP
        positivity
    have hShrink₁ : X^d₁'≤X^(d₁'+1) := by
      have hOne : 1≤X := by unfold X;linarith
      exact pow_le_pow_right₀ hOne (by omega)
    have hS₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hShrink₁ hBen')
      (show (0:ℝ)≤4 by norm_num)
    have hS₂ := mul_le_mul_of_nonneg_right hS₁ (show 0≤(n:ℝ)*Real.exp u by positivity)
    unfold B at *
    nlinarith only [hPhase,hS₂]
  calc
    _ ≤ (n:ℝ)*D*Real.exp u*(B*Z^P)+2*((n:ℝ)*D*Real.exp u*Z^P) := by
      exact add_le_add hPhase' (mul_le_mul_of_nonneg_left (hShrink.trans hLast) (by norm_num))
    _ = (n:ℝ)*D*Real.exp u*((B+2)*Z^P) := by ring
    _ ≤ (n:ℝ)*D*Real.exp u*(n:ℝ)^v := mul_le_mul_of_nonneg_left hScale (by positivity)
    _ = _ := by
      calc
        _ = ((n:ℝ)^(1:ℝ)*(n:ℝ)^v)*D*Real.exp u := by rw [Real.rpow_one];ring
        _ = _ := by rw [←Real.rpow_add hn0]

#print axioms effective_proxy_signed_actual_finite_phase_scale
end
end JSP960.TrueFourCycle

module

-- Unverified source: close one history inequality with its weight held fixed.
public import TrueFourCycleRawProxyVolterraFactor
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

/-! The weights in the (16) application will be the accept-by-t
probabilities at the output horizon. Here W is the curve after the
weight vector has been frozen for the whole history. The proof does
not differentiate those weights or evaluate them at intermediate
history times. -/
namespace JSP960.TrueFourCycle
open Set MeasureTheory intervalIntegral
open scoped Interval
noncomputable section

def rawProxyPrimitive (f : ℝ→ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t,f s

theorem raw_proxy_primitive_continuous (f : ℝ→ℝ) (hf : Continuous f) :
    Continuous (rawProxyPrimitive f) :=
  continuous_iff_continuousAt.mpr (fun t=>(intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 t) hf.aestronglyMeasurable.stronglyMeasurableAtFilter
    hf.continuousAt).continuousAt)

theorem raw_proxy_primitive_mono (f : ℝ→ℝ) (hf : Continuous f)
    (hf₀ : ∀ t∈Icc (0:ℝ) 1,0≤f t) :
    MonotoneOn (rawProxyPrimitive f) (Icc (0:ℝ) 1) := by
  intro s hs t ht hst
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hf.intervalIntegrable 0 s)
    (hf.intervalIntegrable s t)
  have h₀ := intervalIntegral.integral_nonneg (μ:=volume) hst
    (fun x (hx : x∈Icc s t)=>hf₀ x ⟨hs.1.trans hx.1,hx.2.trans ht.2⟩)
  unfold rawProxyPrimitive
  linarith only [h,h₀]

theorem raw_proxy_primitive_nonneg (f : ℝ→ℝ)
    (hf₀ : ∀ t∈Icc (0:ℝ) 1,0≤f t) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    0≤rawProxyPrimitive f u :=
  intervalIntegral.integral_nonneg hu.1 (fun _ ht=>hf₀ _ ⟨ht.1,ht.2.trans hu.2⟩)

theorem raw_proxy_double_primitive_unit_le (f : ℝ→ℝ) (hf : Continuous f)
    (hf₀ : ∀ t∈Icc (0:ℝ) 1,0≤f t) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    rawProxyPrimitive (rawProxyPrimitive f) u≤rawProxyPrimitive f u := by
  let F := rawProxyPrimitive f
  have hF := raw_proxy_primitive_continuous f hf
  have hM := raw_proxy_primitive_mono f hf hf₀
  have hFin : rawProxyPrimitive F u≤∫ s in (0:ℝ)..u,F u :=
    intervalIntegral.integral_mono_on hu.1 (hF.intervalIntegrable 0 u)
      (continuous_const.intervalIntegrable 0 u) (fun x hx=>hM
        ⟨hx.1,hx.2.trans hu.2⟩ hu hx.2)
  exact hFin.trans (by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hu.2 (raw_proxy_primitive_nonneg f hf₀ hu)).trans_eq (one_mul _))

theorem raw_proxy_history_closed (E X W : ℝ→ℝ)
    (hE : Continuous E) (hX : Continuous X) (hW : Continuous W)
    (hE₀ : ∀ t∈Icc (0:ℝ) 1,0≤E t) (hX₀ : ∀ t∈Icc (0:ℝ) 1,0≤X t)
    {b R u : ℝ} (hb : b∈Icc (0:ℝ) 1) (hR : 0≤R) (hu : u∈Icc (0:ℝ) 1)
    (hWin : ∀ t∈Icc (0:ℝ) u,
      W t≤2*E t+10*b*R*X t+6*(∫ s in (0:ℝ)..t,R*X s+W s)) :
    W u≤2*E u+10*b*R*X u+5000*rawProxyPrimitive E u+40000*R*rawProxyPrimitive X u := by
  let A := rawProxyPrimitive E
  let B := rawProxyPrimitive X
  let J := rawProxyPrimitive W
  have hA : 0≤A u := raw_proxy_primitive_nonneg E hE₀ hu
  have hB : 0≤B u := raw_proxy_primitive_nonneg X hX₀ hu
  have hAc := raw_proxy_primitive_continuous E hE
  have hBc := raw_proxy_primitive_continuous X hX
  have hJc := raw_proxy_primitive_continuous W hW
  have hAt (s : ℝ) (hs : s∈Icc (0:ℝ) u) : A s≤A u :=
    raw_proxy_primitive_mono E hE hE₀ ⟨hs.1,hs.2.trans hu.2⟩ hu hs.2
  have hBt (s : ℝ) (hs : s∈Icc (0:ℝ) u) : B s≤B u :=
    raw_proxy_primitive_mono X hX hX₀ ⟨hs.1,hs.2.trans hu.2⟩ hu hs.2
  have hI (s : ℝ) : (∫ v in (0:ℝ)..s,R*X v+W v)=R*B s+J s := by
    have ha := intervalIntegral.integral_add (μ := volume)
      ((continuous_const.mul hX : Continuous (fun v => R * X v)).intervalIntegrable 0 s)
      (hW.intervalIntegrable 0 s)
    rw [show (∫ v in (0:ℝ)..s,R*X v+W v) =
      (∫ v in (0:ℝ)..s,R*X v) + ∫ v in (0:ℝ)..s,W v from ha,
      intervalIntegral.integral_const_mul]
    rfl
  let U (s : ℝ) := 2*E s+10*b*R*X s+6*(R*B s)+6*J s
  have hUc : Continuous U := by
    unfold U
    fun_prop
  have hInt (s : ℝ) (hs : s∈Icc (0:ℝ) u) :
      J s≤2*A u+16*R*B u+(∫ t in (0:ℝ)..s,(6:ℝ)*J t) := by
    have h' : J s≤rawProxyPrimitive U s := intervalIntegral.integral_mono_on hs.1
      (hW.intervalIntegrable 0 s) (hUc.intervalIntegrable 0 s) (fun t ht=>by
        have H := hWin t ⟨ht.1,ht.2.trans hs.2⟩
        rw [hI] at H
        unfold U
        linarith only [H])
    have hSplit : rawProxyPrimitive U s=
      2*A s+10*b*R*B s+(6*R)*rawProxyPrimitive B s+(∫ t in (0:ℝ)..s,(6:ℝ)*J t) := by
      have hC₁ : Continuous (fun t=>2*E t) := continuous_const.mul hE
      have hC₂ : Continuous (fun t=>10*b*R*X t) := continuous_const.mul hX
      have hC₃ : Continuous (fun t=>(6*R)*B t) := continuous_const.mul hBc
      have hC₄ : Continuous (fun t=>6*J t) := continuous_const.mul hJc
      have hI₁ : (∫ t in (0:ℝ)..s,2*E t)=2*A s := by
        unfold A rawProxyPrimitive
        rw [intervalIntegral.integral_const_mul]
      have hI₂ : (∫ t in (0:ℝ)..s,10*b*R*X t)=(10*b*R)*B s := by
        unfold B rawProxyPrimitive
        rw [intervalIntegral.integral_const_mul]
      have hI₃ : (∫ t in (0:ℝ)..s,(6*R)*B t)=(6*R)*rawProxyPrimitive B s := by
        unfold rawProxyPrimitive
        rw [intervalIntegral.integral_const_mul]
      change (∫ t in (0:ℝ)..s,2*E t+10*b*R*X t+6*(R*B t)+6*J t)=_
      simp only [←mul_assoc (6:ℝ) R]
      have h₄ := intervalIntegral.integral_add (μ := volume) (((hC₁.add hC₂).add hC₃).intervalIntegrable 0 s)
        (hC₄.intervalIntegrable 0 s)
      have h₃ := intervalIntegral.integral_add (μ := volume) ((hC₁.add hC₂).intervalIntegrable 0 s)
        (hC₃.intervalIntegrable 0 s)
      have h₂ := intervalIntegral.integral_add (μ := volume) (hC₁.intervalIntegrable 0 s) (hC₂.intervalIntegrable 0 s)
      simp only [Pi.add_apply] at h₄ h₃ h₂
      rw [h₄,h₃,h₂,hI₁,hI₂,hI₃]
    rw [hSplit] at h'
    have hBB := (raw_proxy_double_primitive_unit_le X hX hX₀ ⟨hs.1,hs.2.trans hu.2⟩).trans (hBt s hs)
    have hBR := mul_le_mul_of_nonneg_left (hBt s hs) (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤10) hb.1) hR)
    have hBBR := mul_le_mul_of_nonneg_left hBB (show 0≤6*R by positivity)
    have hbBR := mul_le_mul_of_nonneg_right hb.2 (mul_nonneg hR hB)
    nlinarith only [h',hAt s hs,hBR,hBBR,hbBR]
  have hJ : J u≤(2*A u+16*R*B u)*Real.exp (6*u) := by
    have H := raw_proxy_volterra_factor J (fun _=>(6:ℝ)) hJc continuous_const hu.1
      (fun _ _=>by norm_num) hInt
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using H
  have hExp₆ : Real.exp (6:ℝ)≤404 := by
    rw [show (6:ℝ)=(6:ℕ)*(1:ℝ) by norm_num,Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_d9.le 6).trans (by norm_num)
  have hExp : Real.exp (6*u)≤404 := (Real.exp_le_exp.mpr (by linarith only [hu.2])).trans hExp₆
  have hJ' := hJ.trans (mul_le_mul_of_nonneg_left hExp (show 0≤2*A u+16*R*B u by positivity))
  have hF := hWin u ⟨hu.1,le_rfl⟩
  rw [hI] at hF
  change W u≤2*E u+10*b*R*X u+5000*A u+40000*R*B u
  have hRB := mul_nonneg hR hB
  nlinarith only [hF,hJ',hA,hRB]

#print axioms raw_proxy_history_closed
end
end JSP960.TrueFourCycle

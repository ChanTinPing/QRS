module

public import TrueFourCycleEffectiveSignedResourceProxyPathHomogeneousBillsFullFactorial
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 9500000 in
/-- Pointwise positive common-field activity of every retained word,
including non-induced simple words. Unlike the pre-cut half-factorial,
the full factorial allows an L-uniform exponential envelope at the
physical logarithmic phase. No actual induced config is assumed for
a word that will be charged as a topology error. -/
theorem effective_proxy_uniform_positive_word_amplitude
    {L : ℕ} {D : ℝ} (hD : 0<D)
    (a : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (a i)]
    {t s : ℝ} (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1)
    (hUpper : ∀ i x,x∈Icc (0:ℝ) 1 → offLifetimeTail (a i) x≤2*effectiveProxySafeProfile D x) :
    let μ := fun _ : Fin L=>clockMeasure
    effectiveProxyPositiveMainBill μ a t s+effectiveProxyIndepOverlapBill μ a t s ≤
      (8*(1+2*D)^129)*(D⁻¹)^L := by
  classical
  intro μ
  let p := fun _ : EffectivePathLifeKey L=>effectiveProxyHomogeneousLife D
  let C := (2:ℝ)^(Fintype.card (EffectivePathLifeKey L))
  let R := Real.sqrt (1+2*D)
  let q₀ := 1/R
  let b := paidWindowMass D 1
  let V := (4*b)^L/(L.factorial:ℝ)
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : ∀ i,IsProbabilityMeasure (μ i) := fun _=>by unfold μ;infer_instance
  letI : ∀ i,IsProbabilityMeasure (p i) := fun _=>by unfold p;infer_instance
  have hM : ∀ᵐ m ∂Measure.pi μ,∀ j,m j∈Icc (0:ℝ) 1 :=
    (iid_clock_coordinates_unit (I:=Fin L)).mono (fun _ hm j=>⟨(hm j).1.le,(hm j).2⟩)
  have hR : 0<R := Real.sqrt_pos.mpr (by positivity)
  have hq₀ : 0<q₀ := by unfold q₀;positivity
  have hq₁ : q₀≤1 := by
    unfold q₀
    apply (div_le_iff₀ hR).2
    rw [one_mul,←Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hLower (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
      q₀≤offLifetimeTail (effectiveProxyHomogeneousLife D) x := by
    rw [effective_proxy_homogeneous_life_tail hD]
    unfold q₀ effectiveProxySafeProfile effectiveLinkPhysicalProfile
    rw [max_eq_right hx.1]
    have hx₀ := hx.1
    apply one_div_le_one_div_of_le (by positivity)
    exact Real.sqrt_le_sqrt (by nlinarith only [mul_nonneg hD.le (sub_nonneg.mpr hx.2)])
  have hRel (i) (x) (hx : x∈Icc (0:ℝ) 1) : offLifetimeTail (a i) x≤2*offLifetimeTail (p i) x := by
    rw [show offLifetimeTail (p i) x=effectiveProxySafeProfile D x from effective_proxy_homogeneous_life_tail hD x]
    exact hUpper i x hx
  have hA := effective_proxy_coarse_positive_bills_dominance μ a p
    (by norm_num : (1:ℝ)≤2) hRel hM ht hs
  obtain ⟨hJ,hB⟩ := effective_proxy_homogeneous_positive_bills_full_factorial L
    hD hq₀ hq₁ hLower t s
  have hC : 1≤C := by unfold C; exact one_le_pow₀ (by norm_num)
  have hC₂ : C≤C^2 := by
    simpa only [one_mul,sq] using mul_le_mul_of_nonneg_right hC (show 0≤C by linarith)
  have hCC : C^2=4*(16:ℝ)^L := by
    have hc : Fintype.card (EffectivePathLifeKey L)=2*L+1 := by
      simp only [EffectivePathLifeKey,Fintype.card_sum,Fintype.card_fin]
      omega
    unfold C
    rw [hc,pow_add,pow_mul]
    norm_num
    rw [mul_pow,←pow_mul,show L*2=2*L by omega,pow_mul]
    ring
  have hb : 0≤b := by
    unfold b paidWindowMass
    exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hV : 0≤V := by unfold V;positivity
  have hP : ((L:ℝ)+1)^2≤(4:ℝ)^L := by
    have hN (j : ℕ) : j+1≤2^j := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ];omega
    have hL : (L:ℝ)+1≤2^L := by exact_mod_cast hN L
    exact (pow_le_pow_left₀ (by positivity) hL 2).trans_eq (by
      rw [←pow_mul,show L*2=2*L by omega,pow_mul];norm_num)
  have hMass (x : ℝ) (hx : 0≤x) : x^L/(L.factorial:ℝ)≤Real.exp x := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial x).le_tsum L (fun i _=>by positivity)
  have hExp : Real.exp (256*D*b)=(1+2*D)^128 := by
    have hEq : 256*D*b=(128:ℝ)*Real.log (1+2*D) := by
      unfold b paidWindowMass
      simp only [mul_one]
      field_simp [hD.ne']
      ring
    rw [hEq,show (128:ℝ)=(128:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)]
  have hR₂ : R+1≤2*(1+2*D) := by
    have hQ : 1≤1+2*D := by linarith
    have hS : R≤1+2*D := by
      have hh : 1+2*D≤(1+2*D)^2 := by nlinarith only [mul_nonneg (show 0≤2*D by positivity) (show 0≤1+2*D by positivity)]
      exact (Real.sqrt_le_sqrt hh).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  refine hA.trans ?_
  calc
    _ ≤ C^2*(((2*(L:ℝ)+1)/q₀)*V+((L:ℝ)+1)^2*V) := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul hC₂ hJ (by unfold effectiveProxyPositiveMainBill effectiveProxyProbeProbability; positivity) (by positivity))
        (mul_le_mul_of_nonneg_left hB (by positivity))
    _ = (4*(16:ℝ)^L)*((2*(L:ℝ)+1)*R+((L:ℝ)+1)^2)*V := by
      rw [hCC]
      unfold q₀
      rw [div_div_eq_mul_div,div_one]
      ring
    _ ≤ (4*(16:ℝ)^L)*(((L:ℝ)+1)^2*(R+1))*V := by
      gcongr
      have H : 2*(L:ℝ)+1≤((L:ℝ)+1)^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right H hR.le]
    _ ≤ (4*(16:ℝ)^L)*(4^L*(R+1))*V := by gcongr
    _ = 4*(R+1)*((256*D*b)^L/(L.factorial:ℝ))*(D⁻¹)^L := by
      unfold V
      have hE : (256*D*b)^L*(D⁻¹)^L=(256*b)^L := by
        rw [←mul_pow]
        congr 1
        field_simp [hD.ne']
        ring
      calc
        _ = 4*(R+1)*((256*b)^L/(L.factorial:ℝ)) := by
          rw [show (256:ℝ)=16*4*4 by norm_num]
          simp only [mul_pow]
          ring
        _ = _ := by rw [←hE];ring
    _ ≤ 4*(R+1)*Real.exp (256*D*b)*(D⁻¹)^L := by gcongr; exact hMass _ (by positivity)
    _ ≤ _ := by
      have h4 : 4*(R+1) ≤ 8*(1+2*D) := by linarith only [hR₂]
      rw [hExp,show (129:ℕ) = 128+1 by rfl,pow_succ' (1+2*D) 128,←mul_assoc (8:ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h4 (pow_nonneg (by positivity) 128)) (by positivity)

#print axioms effective_proxy_uniform_positive_word_amplitude
end
end JSP960.TrueFourCycle

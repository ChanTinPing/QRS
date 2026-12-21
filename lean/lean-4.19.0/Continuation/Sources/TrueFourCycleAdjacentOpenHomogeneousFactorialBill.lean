module

-- Source only. Uniform factorial bill before short-path relative calibration.
public import TrueFourCycleEffectiveSignedResourceProxyPathHomogeneousBillsFullFactorial
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.OffPathTiming
open scoped Classical
noncomputable section

private theorem adjacent_open_square_length_pow (L : ℕ) :
    ((L:ℝ)+1)^2≤(4:ℝ)^L := by
  have h (k : ℕ) : (k:ℝ)+1≤(2:ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ]
      have hk : 0≤(k:ℝ) := Nat.cast_nonneg k
      linarith only [hk,ih]
  calc
    _ ≤ ((2:ℝ)^L)^2 := pow_le_pow_left₀ (by positivity) (h L) _
    _ = (4:ℝ)^L := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num

private theorem adjacent_open_coarse_scalar_bill (L : ℕ) {Q V : ℝ}
    (hQ : 0<Q) (hQ₁ : Q≤1) (hV : 0≤V) :
    (2:ℝ)^(2*L+1)*(((2*(L:ℝ)+1)/Q)*V)
      + ((2:ℝ)^(2*L+1))^2*(((L:ℝ)+1)^2*V) ≤
    (12/Q)*((64:ℝ)^L*V) := by
  let C := (2:ℝ)^(2*L+1)
  have hC : 1≤C := one_le_pow₀ (by norm_num)
  have hCC : C≤C^2 := by nlinarith only [hC,mul_nonneg (sub_nonneg.mpr hC) (show 0≤C by linarith)]
  have hCQ : ((L:ℝ)+1)^2≤((L:ℝ)+1)^2/Q := by
    apply (le_div_iff₀ hQ).2
    exact mul_le_of_le_one_right (by positivity) hQ₁
  have hTerms : (2*(L:ℝ)+1)+((L:ℝ)+1)^2≤3*((L:ℝ)+1)^2 := by
    nlinarith only [sq_nonneg (L:ℝ),(show (0:ℝ)≤L from Nat.cast_nonneg L)]
  have hCC' : C^2=4*(16:ℝ)^L := by
    have hc : C=(4:ℝ)^L*2 := by
      unfold C
      rw [pow_succ,pow_mul]
      norm_num
    calc
      _ = ((4:ℝ)^2)^L * 4 := by
        rw [hc,mul_pow,←pow_mul,Nat.mul_comm L 2,pow_mul]
        norm_num
      _ = _ := by norm_num [mul_comm]
  change C*(((2*(L:ℝ)+1)/Q)*V)+C^2*(((L:ℝ)+1)^2*V)≤_
  calc
    _ ≤ C^2*(((2*(L:ℝ)+1)/Q)*V)+C^2*((((L:ℝ)+1)^2/Q)*V) :=
      add_le_add (mul_le_mul_of_nonneg_right hCC (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCQ hV) (by positivity))
    _ = (C^2/Q)*((2*(L:ℝ)+1)+((L:ℝ)+1)^2)*V := by ring
    _ ≤ (C^2/Q)*(3*(4:ℝ)^L)*V := by
      apply mul_le_mul_of_nonneg_right _ hV
      exact mul_le_mul_of_nonneg_left
        (hTerms.trans (mul_le_mul_of_nonneg_left (adjacent_open_square_length_pow L) (by norm_num)))
        (by positivity)
    _ = _ := by rw [hCC',show (64:ℝ)^L=(16:ℝ)^L*(4:ℝ)^L by rw [←mul_pow]; norm_num]; ring

/-- The positive bills control the native-cell absolute value with the SAME
homogeneous one-clock mass and one factorial. This does not equate the
two duplicated banks: they have already been integrated separately. -/
theorem adjacent_open_native_homogeneous_factorial_bill (L : ℕ) {D : ℝ} (hD : 0<D)
    (t s : ℝ) :
    let μ := fun _ : Fin L=>clockMeasure
    let ν := fun _ : EffectivePathLifeKey L=>effectiveProxyHomogeneousLife D
    let C := (2:ℝ)^(Fintype.card (EffectivePathLifeKey L))
    let Q := effectiveProxySafeProfile D 1
    C*effectiveProxyPositiveMainBill μ ν t s + C^2*effectiveProxyIndepOverlapBill μ ν t s ≤
      (12/Q)*(256*paidWindowMass D 1)^L/(L.factorial:ℝ) := by
  dsimp only
  let Q := effectiveProxySafeProfile D 1
  have hQ : 0<Q := by
    unfold Q effectiveProxySafeProfile effectiveLinkPhysicalProfile
    positivity
  have hLower (a : ℝ) (ha : a∈Icc (0:ℝ) 1) :
      Q≤offLifetimeTail (effectiveProxyHomogeneousLife D) a := by
    rw [effective_proxy_homogeneous_life_tail_nonneg hD ha.1]
    unfold Q effectiveProxySafeProfile effectiveLinkPhysicalProfile
    simp only [max_eq_right ha.1,max_eq_right (zero_le_one : (0:ℝ)≤1)]
    apply one_div_le_one_div_of_le (by have ha₀ := ha.1; positivity)
    exact Real.sqrt_le_sqrt (by nlinarith only [mul_le_mul_of_nonneg_left ha.2 hD.le])
  have hQ₁ : Q≤1 := by
    have h := hLower 0 (by norm_num : (0:ℝ)∈Icc 0 1)
    rw [effective_proxy_homogeneous_life_tail_nonneg hD le_rfl] at h
    simpa [effectiveProxySafeProfile,effectiveLinkPhysicalProfile] using h
  let V := (4*paidWindowMass D 1)^L/(L.factorial:ℝ)
  have hV : 0≤V := by
    unfold V paidWindowMass
    exact div_nonneg (pow_nonneg (mul_nonneg (by norm_num)
      (div_nonneg (Real.log_nonneg (by nlinarith only [hD.le])) (by positivity))) _) (by positivity)
  have h := effective_proxy_homogeneous_positive_bills_full_factorial L hD hQ hQ₁ hLower t s
  dsimp only at h
  have hCard : Fintype.card (EffectivePathLifeKey L)=2*L+1 := by
    simp only [EffectivePathLifeKey,Fintype.card_sum,Fintype.card_fin]
    omega
  rw [hCard]
  refine (add_le_add (mul_le_mul_of_nonneg_left h.1 (by positivity))
    (mul_le_mul_of_nonneg_left h.2 (by positivity))).trans ?_
  refine (adjacent_open_coarse_scalar_bill L hQ hQ₁ hV).trans_eq ?_
  unfold V
  rw [show (256*paidWindowMass D 1)^L=(64:ℝ)^L*(4*paidWindowMass D 1)^L by
    rw [←mul_pow]; congr 1; ring]
  ring

#print axioms adjacent_open_native_homogeneous_factorial_bill
end
end JSP960.TrueFourCycle

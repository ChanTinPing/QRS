module

public import CriticalQueryActualLateNativeCalendarPower
@[expose] public section

/-! Finish the scalar part of the true FIFO signed drift bill from
a good literal count calendar. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
set_option linter.unnecessarySeqFocus false

set_option maxHeartbeats 1400000 in
theorem native_predictable_error_count_scale
    (R D t : ℝ) (r K C B : ℕ) (a η : ℝ)
    (hR : 2≤R) (ha : (3/4:ℝ)≤a) (hη : 0≤η)
    (hd : 0≤D) (hD : D≤R) (hr : (r:ℝ)≤2*R)
    (hK : (K:ℝ)≤R^a) (hC : (C:ℝ)+1≤R^η) (hB : (B:ℝ)+1≤R^η)
    (hTail : (r:ℝ)*Real.exp ((r:ℝ)*(D/(R^2-1))*(Real.exp t-1)-t*C)≤R^(-3:ℝ)) :
    0≤actualLateFixedPredictableError (R^2) D t r K C B ∧
      actualLateFixedPredictableError (R^2) D t r K C B≤11*R^(a-1+η) := by
  let N := R^2
  let p := D/(N-1)
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have hn : 0<N := sq_pos_of_pos hR0
  have hn' : 0<N-1 := by unfold N; nlinarith only [hR,sq_nonneg (R-2)]
  have hn2 : N/2≤N-1 := by unfold N; nlinarith only [hR,sq_nonneg (R-2)]
  obtain ⟨hp,hp2,hQ,_⟩ := native_integer_reference_rate_bounds R D r hR hd hD (by positivity) hr
  let q := a-1+η
  have h1 : (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C)≤R^q :=
    hTail.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by unfold q; linarith))
  have h2 : ((K:ℝ)*(C+1))*p≤2*R^q := by
    have h := latePhysicalPowerMul R K (C+1:ℝ) a η hR0 (Nat.cast_nonneg _) (by positivity) hK hC
    have hh := mul_le_mul h hp2 hp (Real.rpow_nonneg hR0.le _)
    apply hh.trans_eq
    rw [show q=(a+η)-1 by unfold q; ring,Real.rpow_sub hR0,Real.rpow_one]
    ring
  have h3 : (r:ℝ)*D/(N*(N-1))≤4*R^q := by
    have hh := mul_le_mul hr hD hd (show 0≤2*R by positivity)
    have hm : (r:ℝ)*D≤2*N := by unfold N; nlinarith only [hh]
    have h := div_le_div_of_nonneg_right hm (mul_nonneg hn.le hn'.le)
    have he : 2*N/(N*(N-1))=2/(N-1) := by field_simp [hn.ne',hn'.ne']; ring
    rw [he] at h
    have hj := div_le_div_of_nonneg_left (show (0:ℝ)≤2 by norm_num) (half_pos hn) hn2
    have hk : 2/(N/2)≤4*R^q := by
      rw [show 2/(N/2)=4*R^(-2:ℝ) by unfold N; rw [Real.rpow_neg hR0.le,Real.rpow_two]; ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by unfold q; linarith)) (by norm_num)
    exact h.trans (hj.trans hk)
  have h4 : (2*(r:ℝ)/N)*((K:ℝ)*(B+1))≤4*R^q := by
    have h := latePhysicalPowerMul R K (B+1:ℝ) a η hR0 (Nat.cast_nonneg _) (by positivity) hK hB
    have hh := mul_le_mul hQ h (by positivity : 0≤(K:ℝ)*(B+1)) (by positivity : 0≤4/R)
    apply hh.trans_eq
    rw [show q=(a+η)-1 by unfold q; ring,Real.rpow_sub hR0,Real.rpow_one]
    ring
  have hKCast : ((K*(C+1):ℕ):ℝ)=(K:ℝ)*(C+1) := by push_cast; rfl
  have hBCast : ((K*B+K:ℕ):ℝ)=(K:ℝ)*(B+1) := by push_cast; ring
  unfold actualLateFixedPredictableError
  rw [hKCast,hBCast]
  change 0≤_ ∧ _≤_
  constructor
  · positivity
  · change _+((K:ℝ)*(C+1))*p+((r:ℝ)*D)/(N*(N-1))+
      2*((r:ℝ)/N)*((K:ℝ)*(B+1))≤_
    rw [show 2*((r:ℝ)/N)=2*(r:ℝ)/N by ring]
    change (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C)+((K:ℝ)*(C+1))*p+
      ((r:ℝ)*D)/(N*(N-1))+((2*(r:ℝ)/N)*((K:ℝ)*(B+1)))≤11*R^q
    linarith only [h1,h2,h3,h4]

set_option maxHeartbeats 1300000 in
theorem native_late_signed_lump_power
    (R K r b e F Q J C ℓ debt a η : ℝ)
    (hR : 2≤R) (ha : (3/4:ℝ)≤a) (hη : 0≤η)
    (hK0 : 0<K) (hr0 : 0≤r) (hb0 : 0≤b) (he0 : 0≤e)
    (hF0 : 0≤F) (hQ0 : 0≤Q) (hJ0 : 0≤J) (hC0 : 0≤C)
    (hℓ0 : 0≤ℓ) (hd0 : 0≤debt)
    (hK : K≤R^a) (hr : r≤2*R) (hb : b≤R^η) (he : e≤R^(-2:ℝ))
    (hF : F≤R^(a+1+η)) (hQ : Q≤13*R^(a/2+2*η)) (hJ : J≤9*R^(2*a-1+2*η))
    (hC : C≤R^η) (hℓ : ℓ≤R^η) (hd : debt≤11*R^(a-1+η)) :
    let Z := intervalThreshold (C*b) 1 K ℓ
    let U := Z+b*Q+(b*debt+e)*K+b*(r/R^2)*√(K*F)+b*J
    0≤U ∧ U≤40*R^(2*a-1+3*η) := by
  dsimp only
  let Z := intervalThreshold (C*b) 1 K ℓ
  let U := Z+b*Q+(b*debt+e)*K+b*(r/R^2)*√(K*F)+b*J
  let w := 2*a-1+3*η
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have h0 (x : ℝ) : 0≤R^x := Real.rpow_nonneg hR0.le _
  have mono {x : ℝ} (hx : x≤w) : R^x≤R^w := Real.rpow_le_rpow_of_exponent_le hR1 hx
  have hSub (y v k : ℝ) (hy : 0≤y) (hv : 0≤v) (hk : 0≤k)
      {α β : ℝ} (hA : y≤R^α) (hB : v≤k*R^β) :
      y*v≤k*R^(α+β) := by
    have h := mul_le_mul hA hB hv (h0 _)
    apply h.trans_eq
    rw [Real.rpow_add hR0]
    ring
  have ht : Z≤4*R^w := by
    unfold Z
    rw [native_interval_threshold_eq _ _ _ hK0 hℓ0]
    have hh := latePhysicalPowerMul R C b η η hR0 hC0 hb0 hC hb
    have he' := native_sqrt_power_upper hR0 (mul_nonneg hℓ0 hK0.le)
      (latePhysicalPowerMul R ℓ K η a hR0 hℓ0 hK0.le hℓ hK)
    have hm := latePhysicalPowerMul R (C*b) _ (η+η) ((η+a)/2) hR0 (by positivity)
      (Real.sqrt_nonneg _) hh he'
    have ht := hm.trans (mono (by unfold w; linarith))
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0≤(4:ℝ) by norm_num)]
  have hBQ : b*Q≤13*R^w :=
    (hSub b Q 13 hb0 hQ0 (by norm_num) hb hQ).trans
      (mul_le_mul_of_nonneg_left (mono (by unfold w; linarith)) (by norm_num))
  have hBDK : (b*debt)*K≤11*R^w := by
    have h := hSub b debt 11 hb0 hd0 (by norm_num) hb hd
    have hh := hSub K (b*debt) 11 hK0.le (by positivity) (by norm_num) hK h
    have hm := mul_le_mul_of_nonneg_left (mono (show a+(η+(a-1+η))≤w by unfold w; linarith))
      (show (0:ℝ)≤11 by norm_num)
    have hx := hh.trans hm
    nlinarith only [hx]
  have hEK : e*K≤R^w :=
    (latePhysicalPowerMul R e K (-2) a hR0 he0 hK0.le he hK).trans (mono (by unfold w; linarith))
  have hRoot : b*(r/R^2)*√(K*F)≤2*R^w := by
    have hc := div_le_div_of_nonneg_right hr (sq_nonneg R)
    have hq : r/R^2≤2*R^(-1:ℝ) := hc.trans_eq (by rw [Real.rpow_neg hR0.le,Real.rpow_one]; field_simp [hR0.ne']; ring)
    have hB := hSub b (r/R^2) 2 hb0 (by positivity) (by norm_num) hb hq
    have hs := native_sqrt_power_upper hR0 (by positivity : 0≤K*F)
      (latePhysicalPowerMul R K F a (a+1+η) hR0 hK0.le hF0 hK hF)
    have h := hSub (√(K*F)) (b*(r/R^2)) 2 (Real.sqrt_nonneg _) (by positivity) (by norm_num) hs hB
    have hmono := mul_le_mul_of_nonneg_left (mono (show (a+(a+1+η))/2+(η-1)≤w by unfold w; linarith))
      (show (0:ℝ)≤2 by norm_num)
    have hh := h.trans hmono
    rwa [mul_comm] at hh
  have hBJ : b*J≤9*R^w :=
    (hSub b J 9 hb0 hJ0 (by norm_num) hb hJ).trans
      (mul_le_mul_of_nonneg_left (mono (by unfold w; linarith)) (by norm_num))
  change 0≤U ∧ U≤40*R^w
  refine ⟨by unfold U Z intervalThreshold; positivity,?_⟩
  unfold U
  nlinarith only [ht,hBQ,hBDK,hEK,hRoot,hBJ,h0 w]

#print axioms native_late_signed_lump_power
end
end JSP960.CriticalQuery.FixedSample

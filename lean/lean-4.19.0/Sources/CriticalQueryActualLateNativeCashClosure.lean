module

public import CriticalQueryActualLateNativeSignedCashPower
@[expose] public section

/-! Scalar closure of the entire seven-term count budget. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 1400000 in
theorem native_closed_calendar_cash
    (R D t b e A δ ℓ O τ a η : ℝ) (r K Δ C B M : ℕ)
    (hR : 2≤R) (ha : (3/4:ℝ)≤a) (ha' : a<4/5)
    (hη : 0≤η) (h40 : 40≤R^η)
    (hD : 0≤D) (hD' : D≤R) (hr : 1≤r) (hr' : (r:ℝ)≤2*R)
    (hK : 0<K) (hK' : (K:ℝ)≤R^a)
    (hΔ : (Δ:ℝ)≤2*R) (hC : (C:ℝ)+1≤R^η) (hB : (B:ℝ)+1≤R^η)
    (hb0 : 0≤b) (hb : b≤R^η) (he0 : 0≤e) (he : e≤R^(-2:ℝ))
    (hA0 : 0≤A) (hA : A≤R^η)
    (hδ0 : 0≤δ) (hδ : δ≤R^(-1/3+η))
    (hℓ0 : 0≤ℓ) (hℓ : ℓ≤R^η) (hM : (M:ℝ)≤1+2*R*δ)
    (hO0 : 0≤O) (hO : O≤R^(2-τ))
    (hT : (r:ℝ)*Real.exp ((r:ℝ)*(D/(R^2-1))*(Real.exp t-1)-t*C)≤R^(-3:ℝ)) :
    let n := R^2
    let p := D/(n-1)
    let F := R^(a+1+η)
    let Φ := R^(a-1+η)
    let L := R^(a-1+η)
    let Y := intervalThreshold ((C:ℝ)+1) 1 (K:ℝ) ℓ
    let T := (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C)
    let Q := 1+2*Y+(M:ℝ)*δ+(K:ℝ)*T
    let J := 1+Y+(K:ℝ)*(δ+((K*(C+1):ℕ):ℝ)*p+T)
    let Z := intervalThreshold ((C:ℝ)*b) 1 (K:ℝ) ℓ
    terminalLateJointCash n D r K Δ C B (1/32:ℝ) t b e F Φ L Q J Z O A
       (actualLateFixedPredictableError n D t r K C B)
       ≤804*R^(a-1)+7168*(22*R^(5*a-4+16*η)+R^(-τ)) := by
  dsimp only
  let n := R^2
  let p := D/(n-1)
  let F := R^(a+1+η)
  let Φ := R^(a-1+η)
  let L := R^(a-1+η)
  let Y := intervalThreshold ((C:ℝ)+1) 1 (K:ℝ) ℓ
  let T := (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C)
  let Q := 1+2*Y+(M:ℝ)*δ+(K:ℝ)*T
  let J := 1+Y+(K:ℝ)*(δ+((K*(C+1):ℕ):ℝ)*p+T)
  let Z := intervalThreshold ((C:ℝ)*b) 1 (K:ℝ) ℓ
  let debt := actualLateFixedPredictableError n D t r K C B
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have hr0 : (0:ℝ)≤r := by positivity
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  have hK0 : (0:ℝ)<K := by exact_mod_cast hK
  have hT0 : 0≤T := by unfold T; positivity
  have hCast : ((K*(C+1):ℕ):ℝ)=(K:ℝ)*((C:ℝ)+1) := by push_cast; rfl
  obtain ⟨hp,hp2,_,_⟩ := native_integer_reference_rate_bounds R D r hR hD hD' hr0 hr'
  have hCal := native_calendar_width_root_power R K C δ p ℓ M T a η hR ha (by linarith) hη
    hK0 (by positivity) hδ0 hp hℓ0 (by positivity) hT0 hK' hC hδ hp2 hℓ hM hT
  dsimp only at hCal
  rw [←hCast] at hCal
  change 0≤Q ∧ Q≤13*R^(a/2+2*η) ∧ 0≤J ∧ J≤9*R^(2*a-1+2*η) at hCal
  obtain ⟨hQ0,hQ,hJ0,hJ⟩ := hCal
  obtain ⟨hd0,hd⟩ := native_predictable_error_count_scale R D t r K C B a η hR ha hη hD hD'
    hr' hK' hC hB hT
  have hU := native_late_signed_lump_power R K r b e F Q J C ℓ debt a η hR ha hη hK0 hr0 hb0 he0
    (by unfold F; positivity) hQ0 hJ0 (Nat.cast_nonneg _) hℓ0 hd0 hK' hr' hb he
    le_rfl hQ hJ ((show (C:ℝ)≤(C:ℝ)+1 by linarith).trans hC) hℓ hd
  let U := Z+b*Q+(b*debt+e)*K+b*((r:ℝ)/R^2)*√((K:ℝ)*F)+b*J
  change 0≤U ∧ U≤40*R^(2*a-1+3*η) at hU
  have hU' : 0≤U ∧ U≤R^(2*a-1+4*η) := by
    refine ⟨hU.1,hU.2.trans ?_⟩
    have hh := mul_le_mul_of_nonneg_right h40 (Real.rpow_nonneg hR0.le (2*a-1+3*η))
    exact hh.trans_eq (by rw [←Real.rpow_add hR0]; congr 1; ring)
  have hJ' : J≤R^(2*a-1+4*η) := by
    refine hJ.trans ?_
    have h9 : 9≤R^(2*η) := (show (9:ℝ)≤40 by norm_num).trans
      (h40.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)))
    have hh := mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg hR0.le (2*a-1+2*η))
    exact hh.trans_eq (by rw [←Real.rpow_add hR0]; congr 1; ring)
  have hTail : Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*C)≤1/R := by
    have hh := (le_mul_of_one_le_left (Real.exp_nonneg _) hr1).trans hT
    exact hh.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (show (-3:ℝ)≤ -1 by norm_num)).trans_eq
      (by rw [Real.rpow_neg hR0.le,Real.rpow_one,one_div]))
  have hbexp : (B:ℝ)≤R^(4*η) := (show (B:ℝ)≤(B:ℝ)+1 by linarith).trans
    (hB.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)))
  have hAexp : A≤R^(4*η) := hA.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
  have hFexp : F≤R^(a+1+4*η) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hΦexp : Φ≤R^(a-1+4*η) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hLexp : L≤R^(a-1+4*η) := hΦexp
  have h2 : 2≤R^(4*η) := (show (2:ℝ)≤40 by norm_num).trans
    (h40.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)))
  have hCash := native_late_seven_term_cash_power R D r K Δ C B a t b e F Φ L Q J Z O A (4*η) τ
    hR ha (by positivity) h2 hD hD' hr0 hr' (Nat.cast_nonneg _) hΔ hK0.le (Nat.cast_nonneg _) hJ0 hA0
    (by unfold F; positivity) (by unfold Φ; positivity) (by unfold L; positivity)
    hK' hbexp hAexp hFexp hΦexp hLexp hJ' hO hO0 hTail debt hU'
  change terminalLateJointCash n D r K Δ C B (1/32:ℝ) t b e F Φ L Q J Z O A debt≤_
  exact hCash.trans_eq (by rw [show 4*(4*η)=16*η by ring])

#print axioms native_closed_calendar_cash
end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryActualLateJointTailTV
public import CriticalQueryActualLateNativeMarkerAsymptotic
@[expose] public section

/-! Seven-term integer offspring Hellinger budget, evaluated in the
same literal host corridor used by the exact-marker calculation. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

theorem native_integer_reference_rate_bounds
    (R D r : ℝ) (hR : 2≤R) (hd : 0≤D) (hD : D≤R) (_hr : 0≤r) (hrr : r≤2*R) :
    let n := R^2
    let p := D/(n-1)
    0≤p ∧ p≤2/R ∧ 2*r/n≤4/R ∧ |p*D-D^2/n|≤2/R^2 := by
  dsimp only
  let n := R^2
  let p := D/(n-1)
  have hR0 : 0<R := by linarith
  have hn0 : 0<n := sq_pos_of_pos hR0
  have hn : n/2≤n-1 := by unfold n; nlinarith only [hR,sq_nonneg (R-2)]
  have hn1 : 0<n-1 := (half_pos hn0).trans_le hn
  have hp : 0≤p := div_nonneg hd hn1.le
  have hp2 : p≤2/R := by
    have hh := div_le_div_of_nonneg_left hd (half_pos hn0) hn
    have hD' := div_le_div_of_nonneg_right hD (half_pos hn0).le
    exact hh.trans (hD'.trans_eq (by unfold n; field_simp [hR0.ne']; ring))
  have hQ : 2*r/n≤4/R := by
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrr (show 0≤(2:ℝ) by norm_num)) hn0.le
    exact h.trans_eq (by unfold n; field_simp [hR0.ne']; ring)
  have hId : p*D-D^2/n=D^2/(n*(n-1)) := by
    unfold p
    field_simp [hn0.ne',hn1.ne']; ring
  have hEq : |p*D-D^2/n|≤2/R^2 := by
    rw [hId,abs_of_nonneg (by positivity)]
    have h1 : D^2≤n := (sq_le_sq₀ hd hR0.le).mpr hD
    have hh := div_le_div_of_nonneg_right h1 (mul_nonneg hn0.le hn1.le)
    have he : n/(n*(n-1))=1/(n-1) := by field_simp [hn0.ne',hn1.ne']
    rw [he] at hh
    exact hh.trans ((div_le_div_of_nonneg_left zero_le_one (half_pos hn0) hn).trans_eq
      (by change 1/(n/2)=2/n; rw [one_div_div]))
  exact ⟨hp,hp2,hQ,hEq⟩

set_option linter.unnecessarySeqFocus false in
theorem native_integer_deterministic_Hellinger_base
    (R D r Δ C t : ℝ) (hR : 2≤R) (hd : 0≤D) (hD : D≤R)
    (hr : 0≤r) (hrr : r≤2*R) (_hΔ : 0≤Δ) (hΔR : Δ≤2*R)
    (hTail : Real.exp (r*(D/(R^2-1))*(Real.exp t-1)-t*C)≤1/R) :
    literalLateRowDeterministicBase (R^2) D r Δ C t≤804/R := by
  obtain ⟨hp,hp2,hQ,_⟩ := native_integer_reference_rate_bounds R D r hR hd hD hr hrr
  let p := D/(R^2-1)
  let Q := 2*r/R^2
  have hR0 : 0<R := by linarith
  have hQ0 : 0≤Q := by dsimp [Q]; positivity
  have h1 : 4*Δ/R^2≤8/R := by
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΔR (show 0≤(4:ℝ) by norm_num)) (sq_nonneg R)
    exact h.trans_eq (by field_simp [hR0.ne']; ring)
  have h2 : Δ*Q^2≤32/R := by
    have hh := mul_le_mul hΔR ((sq_le_sq₀ hQ0 (by positivity)).mpr hQ)
      (sq_nonneg Q) (by positivity : 0≤2*R)
    exact hh.trans_eq (by field_simp [hR0.ne']; ring)
  have h3 : r*p^2≤8/R := by
    have hh := mul_le_mul hrr ((sq_le_sq₀ hp (by positivity)).mpr hp2)
      (sq_nonneg p) (by positivity : 0≤2*R)
    exact hh.trans_eq (by field_simp [hR0.ne']; ring)
  let Z := Real.exp (r*p*(Real.exp t-1)-t*C)
  change 2*(16*(4*Δ/R^2)+8*Δ*Q^2+2*r*p^2)+4*Z≤_
  have h4 : Z≤1/R := hTail
  have h5 := add_le_add (mul_le_mul_of_nonneg_left h1 (show 0≤(16:ℝ) by norm_num))
    (mul_le_mul_of_nonneg_left h2 (show 0≤(8:ℝ) by norm_num))
  have h6 := add_le_add h5 (mul_le_mul_of_nonneg_left h3 (show 0≤(2:ℝ) by norm_num))
  have h7 := add_le_add (mul_le_mul_of_nonneg_left h6 (show 0≤(2:ℝ) by norm_num))
    (mul_le_mul_of_nonneg_left h4 (show 0≤(4:ℝ) by norm_num))
  convert h7 using 1 <;> ring

set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 1400000 in
theorem native_late_seven_term_cash_power
    (R D r K Δ C B a t b e F Φ L Q J Z O A eps δ : ℝ)
    (hR : 2≤R) (ha : (3/4:ℝ)≤a) (heps : 0≤eps) (hSmall : 2≤R^eps)
    (hd : 0≤D) (hD : D≤R) (hr : 0≤r) (hrr : r≤2*R) (hΔ : 0≤Δ) (hΔR : Δ≤2*R)
    (hK0 : 0≤K) (hB0 : 0≤B) (hJ0 : 0≤J) (hA0 : 0≤A)
    (hF0 : 0≤F) (hΦ0 : 0≤Φ) (hL0 : 0≤L)
    (hK : K≤R^a) (hB : B≤R^eps) (hA : A≤R^eps)
    (hF : F≤R^(a+1+eps)) (hΦ : Φ≤R^(a-1+eps)) (hL : L≤R^(a-1+eps))
    (hJ : J≤R^(2*a-1+eps)) (hO : O≤R^(2-δ)) (hO0 : 0≤O)
    (hTail : Real.exp (r*(D/(R^2-1))*(Real.exp t-1)-t*C)≤1/R)
    (debt : ℝ)
    (hU : let U := Z+b*Q+(b*debt+e)*K+b*(r/R^2)*√(K*F)+b*J
      0≤U ∧ U≤R^(2*a-1+eps)) :
    terminalLateJointCash (R^2) D r K Δ C B (1/32:ℝ) t b e F Φ L Q J Z O A debt≤
      804*R^(a-1)+7168*(22*R^(5*a-4+4*eps)+R^(-δ)) := by
  let n := R^2
  let p := D/(n-1)
  let U := Z+b*Q+(b*debt+e)*K+b*(r/n)*√(K*F)+b*J
  let S := F+O+3*K^2*L+K*latePhysicalSquareCommon p D n K B J A F Φ U
  have hR1 : 1≤R := by linarith
  have hR0 : 0<R := by linarith
  have hn0 : 0<n := sq_pos_of_pos hR0
  obtain ⟨hp,hp2,hQ,hMismatch⟩ := native_integer_reference_rate_bounds R D r hR hd hD hr hrr
  have hp' : p≤R^(-1+eps) := by
    rw [Real.rpow_add hR0,Real.rpow_neg hR0.le,Real.rpow_one]
    exact hp2.trans (by
      have h := mul_le_mul_of_nonneg_left hSmall (inv_nonneg.mpr hR0.le)
      simpa only [div_eq_mul_inv,mul_comm] using h)
  have hM' : |p*D-D^2/n|≤R^(-1+eps) := by
    refine hMismatch.trans ((div_le_div_of_nonneg_left (by norm_num) hR0 ?_).trans ?_)
    · nlinarith only [mul_le_mul_of_nonneg_right hR1 hR0.le]
    · rw [Real.rpow_add hR0,Real.rpow_neg hR0.le,Real.rpow_one]
      have h := mul_le_mul_of_nonneg_left hSmall (inv_nonneg.mpr hR0.le)
      simpa only [div_eq_mul_inv,mul_comm] using h
  have hPow := actual_late_seven_term_scaled_power R K B p D n J A F Φ L U O eps a δ hR1 ha heps
    hK0 hB0 hp hJ0 hA0 hF0 hΦ0 hL0 hU.1 hK hB hp' hA hF hΦ hL hJ hU.2 hO hM'
  have hS : 0≤S := by
    unfold S
    have hZ := latePhysicalSquareCommon_nonneg p D n K B J A F Φ U hK0 hF0 hΦ0
    positivity
  have hTerm := native_integer_deterministic_Hellinger_base R D r Δ C t hR hd hD hr hrr hΔ hΔR hTail
  have hBase : K*literalLateRowDeterministicBase n D r Δ C t≤804*R^(a-1) := by
    apply (mul_le_mul hK hTerm (by unfold literalLateRowDeterministicBase; positivity)
      (Real.rpow_nonneg hR0.le _)).trans_eq
    rw [Real.rpow_sub hR0,Real.rpow_one]
    ring
  have hQ2 : (2*r/n)^2≤(4/R)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hQ
  have hQ3 : (14*(2*r/n)^2/(1/32:ℝ))*S≤7168*(S/R^2) := by
    have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hQ2 (show 0≤(14:ℝ) by norm_num)) (show 0≤(1/32:ℝ) by norm_num)) hS
    exact h.trans_eq (by field_simp [hR0.ne'] <;> ring <;> simp)
  unfold terminalLateJointCash
  change K*literalLateRowDeterministicBase n D r Δ C t+(14*(2*r/n)^2/(1/32:ℝ))*S≤_
  exact add_le_add hBase (hQ3.trans (mul_le_mul_of_nonneg_left hPow (by norm_num)))

#print axioms native_late_seven_term_cash_power
end
end JSP960.CriticalQuery.FixedSample

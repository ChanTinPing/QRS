module

public import CriticalQueryTrueResidualForestNativeRetainedRings
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

theorem forest_descFactorial_ratio_window (N k m : ℕ)
    (hN : 0<N) (hk : 0<k) (hm : m≤k) (hkN : k≤N) :
    let p : ℝ := (k:ℝ)/N
    let q : ℝ := (k.descFactorial m:ℝ)/N.descFactorial m
    (1-(m:ℝ)^2/k)*p^m≤q ∧ q≤p^m := by
  dsimp only
  have den (l : ℕ) (hl : l≤N) : 0<(N.descFactorial l:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h=>not_lt_of_ge hl (Nat.descFactorial_eq_zero_iff_lt.mp h))
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hu (l : ℕ) (hl : l≤k) :
      ((k.descFactorial l:ℕ):ℝ)/N.descFactorial l≤((k:ℝ)/N)^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.descFactorial_succ k,Nat.descFactorial_succ N,Nat.cast_mul,Nat.cast_mul,
        mul_div_mul_comm,pow_succ,mul_comm (((k:ℝ)/N)^l)]
      apply mul_le_mul _ (ih (by omega)) (by positivity) (by positivity)
      apply (div_le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt (show l<N by omega)) hN').mpr
      rw [Nat.cast_sub (by omega : l≤k),Nat.cast_sub (by omega : l≤N)]
      have h : 0≤((N:ℝ)-k)*(l:ℝ) := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hkN)) (by positivity)
      linarith only [h]
  refine ⟨?_,hu m hm⟩
  have hr : 0≤(k:ℝ)-m := sub_nonneg.mpr (by exact_mod_cast hm)
  have hlow (l : ℕ) (hl : l≤m) : ((k:ℝ)-m)^l≤(k.descFactorial l:ℝ) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ,Nat.descFactorial_succ,Nat.cast_mul,mul_comm (((k:ℝ)-m)^l)]
      apply mul_le_mul _ (ih (by omega)) (by positivity) (by positivity)
      rw [Nat.cast_sub (by omega : l≤k)]
      exact sub_le_sub_left (by exact_mod_cast (show l≤m by omega)) _
  have hD : (N.descFactorial m:ℝ)≤(N:ℝ)^m := by exact_mod_cast Nat.descFactorial_le_pow N m
  have hL : (((k:ℝ)-m)/(N:ℝ))^m≤(k.descFactorial m:ℝ)/N.descFactorial m := by
    rw [div_pow]
    apply (div_le_div_iff₀ (pow_pos hN' _) (den m (hm.trans hkN))).mpr
    exact mul_le_mul (hlow m le_rfl) hD (den m (hm.trans hkN)).le (by positivity)
  have hz : 0≤(m:ℝ)/(k:ℝ) := by positivity
  have zz : (m:ℝ)/(k:ℝ)≤1 := (div_le_one hk').mpr (by exact_mod_cast hm)
  have hB := one_add_mul_le_pow (a:= -((m:ℝ)/k)) (by linarith only [zz] : (-2:ℝ)≤ -((m:ℝ)/k)) m
  have h1 : 1+(m:ℝ)*(-((m:ℝ)/k))=1-(m:ℝ)^2/k := by ring
  have h2 : (1+ -((m:ℝ)/k))*((k:ℝ)/N)=((k:ℝ)-m)/N := by field_simp; ring
  rw [h1] at hB
  exact ((mul_le_mul_of_nonneg_right hB (by positivity : 0≤((k:ℝ)/N)^m)).trans_eq
    (by rw [←mul_pow,h2])).trans hL

theorem forest_retained_ring_calibration (N k m : ℕ) (Z lam E : ℝ)
    (hN : 0<N) (hk : 0<k) (hm : m≤k) (hkN : k≤N) (hl : 0≤lam) (hE : 0≤E)
    (hZ : |Z-lam^m|≤lam^m*E) :
    let q : ℝ := (k.descFactorial m:ℝ)/N.descFactorial m
    let z : ℝ := (k:ℝ)*lam/N
    |q*Z-z^m|≤(E+(m:ℝ)^2/k)*z^m := by
  dsimp only
  let q : ℝ := (k.descFactorial m:ℝ)/N.descFactorial m
  let p : ℝ := (k:ℝ)/N
  have hq : 0≤q := by positivity
  have hP : 0≤p^m := by positivity
  obtain ⟨hqu,hql⟩ := forest_descFactorial_ratio_window N k m hN hk hm hkN
  change (1-(m:ℝ)^2/k)*p^m≤q at hqu
  change q≤p^m at hql
  have he := mul_le_mul_of_nonneg_left hZ hq
  have hmP : |q-p^m|≤((m:ℝ)^2/k)*p^m := by
    rw [abs_of_nonpos (sub_nonpos.mpr hql)]
    linarith only [hqu]
  change |q*Z-((k:ℝ)*lam/N)^m|≤_
  rw [show (k:ℝ)*lam/N=p*lam by unfold p; ring, mul_pow]
  rw [show q*Z-p^m*lam^m=q*(Z-lam^m)+(q-p^m)*lam^m by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul q,abs_of_nonneg hq,abs_mul (q-p^m),abs_of_nonneg (pow_nonneg hl _)]
  calc
    _ ≤ q*(lam^m*E)+((m:ℝ)^2/k)*p^m*lam^m :=
      add_le_add he (mul_le_mul_of_nonneg_right hmP (pow_nonneg hl _))
    _ ≤ p^m*(lam^m*E)+((m:ℝ)^2/k)*p^m*lam^m :=
      add_le_add_right (mul_le_mul_of_nonneg_right hql (by positivity)) _
    _ = _ := by ring

#print axioms forest_retained_ring_calibration
#print axioms forest_descFactorial_ratio_window
end
end JSP960.CriticalQuery.FixedSample

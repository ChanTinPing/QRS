module


public import BookPrivateCavitySameMStaticPositiveT4Asym
public import BookPrivateCavitySameMStaticPositiveT4Nominal
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival
open IntegerCut OffPathEnvelope SpreadFromGuard
open Filter Asymptotics
open scoped Topology
noncomputable section

def t4CutBase (n : ℕ) : ℝ := t4CutP n*benchmark (lowerCommonD n) 1
def t4CutS (a q : ℝ) (k n : ℕ) : ℝ :=
  uniformSpreadMultiplier (k+6*t4Depth q n+1) (lowerCommonSteps n) ((n:ℝ)^(2*sharedCutEta))
    ((n:ℝ)^(-a)) (lowerCommonM₀ n)
def t4CutError (a q : ℝ) (k v n : ℕ) : ℝ :=
  let p := t4CutP n
  let x := (n:ℝ)
  let S := t4CutS a q k n
  let C := (v:ℝ)^2 + (16*((v:ℝ)+4))/((3:ℝ)/4)^2*(scale (lowerCommonD n))^27
  (k:ℝ)^2*(x^(-q)*S*p^k+S*p^(k+1)*C)

set_option linter.unnecessarySeqFocus false in
theorem t4_cut_errors_tend_zero {a : ℝ} (ha : 0<a) (q : ℝ) (hq : 0≤q) (k v : ℕ)
    (hqk : (k:ℝ)<q) (hkη : ((k:ℝ)+55)*sharedCutEta<1/2) :
    Tendsto (fun n => t4CutError a q k v n/(t4CutBase n)^k) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => 5*(n:ℝ)^(-q)/(t4CutBase n)^k) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => 5*(n:ℝ)^(-q)/(t4CutP n)^k) atTop (𝓝 0) := by
  let C := (v:ℝ)^2+16*((v:ℝ)+4)/((3:ℝ)/4)^2*9^27
  have hC : 0≤C := by dsimp [C]; positivity
  have hη : 0≤sharedCutEta := by norm_num [sharedCutEta]
  have hη1 : sharedCutEta≤1 := by norm_num [sharedCutEta]
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow {b : ℝ} (hb : b<0) : Tendsto (fun n : ℕ=>(n:ℝ)^b) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0< -b by linarith)).comp hCast
    simpa only [neg_neg] using! h
  have h1 := (hpow (show -q+sharedCutEta*(k:ℝ)<0 from by
    have h := mul_le_mul_of_nonneg_right hη1 (Nat.cast_nonneg (α:=ℝ) k)
    linarith)).const_mul (3^k:ℝ)
  have h2 := (hpow (show ((k:ℝ)+55)*sharedCutEta-1/2<0 by linarith)).const_mul (2*C*3^k)
  have hB := ((h1.add h2).mul (t4_cut_spread_limit ha q hq k).2).const_mul ((k:ℝ)^2)
  have hB3 := (hpow (show -q+(k:ℝ)<0 by linarith)).const_mul (5*3^k:ℝ)
  simp only [mul_zero,add_zero,zero_mul] at hB hB3
  have hN : ∀ᶠ n : ℕ in atTop,
      0≤t4CutError a q k v n/(t4CutBase n)^k ∧
      t4CutError a q k v n/(t4CutBase n)^k ≤
        (k:ℝ)^2*((3^k*(n:ℝ)^(-q+sharedCutEta*(k:ℝ))+
          2*C*3^k*(n:ℝ)^(((k:ℝ)+55)*sharedCutEta-1/2))*t4CutS a q k n) ∧
      0≤5*(n:ℝ)^(-q)/(t4CutBase n)^k ∧
      5*(n:ℝ)^(-q)/(t4CutBase n)^k ≤ (5*3^k)*(n:ℝ)^(-q+(k:ℝ)) ∧
      0≤5*(n:ℝ)^(-q)/(t4CutP n)^k ∧
      5*(n:ℝ)^(-q)/(t4CutP n)^k ≤ (5*3^k)*(n:ℝ)^(-q+(k:ℝ)) := by
    filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
    let x : ℝ := n
    let p := t4CutP n
    let D := lowerCommonD n
    let Q := benchmark D 1
    let S := t4CutS a q k n
    let V := (v:ℝ)^2+16*((v:ℝ)+4)/((3:ℝ)/4)^2*(scale D)^27
    have hx1 : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤n by omega)
    have hx : 0<x := by linarith
    have hco := integer_cut_polynomial_corridor hη (by norm_num [sharedCutEta]) hn
    have hp : 0<p := (Real.rpow_pos_of_pos hx _).trans_le hco.1
    have hD : 0<D := (Real.rpow_pos_of_pos hx _).trans_le hco.2.2.1
    have hQ : 0<Q := benchmark_pos hD.le (by norm_num)
    have hS : 0≤S := Real.exp_nonneg _
    have hVn : 0≤V := by
      have h0 := scale_pos hD.le
      dsimp [V]
      positivity
    have hV : V≤C*x^(54*sharedCutEta) := by
      have h0 := scale_pos hD.le
      have h1 : 1≤x^(54*sharedCutEta) := Real.one_le_rpow hx1 (by positivity)
      have hSc := pow_le_pow_left₀ h0.le (t4_cut_scale_upper hn) (27:ℕ)
      have hEq : (9*x^(2*sharedCutEta))^(27:ℕ) = 9^(27:ℕ)*x^(54*sharedCutEta) := by
        rw [mul_pow,←Real.rpow_natCast (x^(2*sharedCutEta)),←Real.rpow_mul hx.le]
        congr 2
        push_cast
        ring
      change _≤(9*x^(2*sharedCutEta))^(27:ℕ) at hSc
      rw [hEq] at hSc
      have hM := mul_le_mul_of_nonneg_left hSc
        (by positivity : 0≤(16*((v:ℝ)+4))/((3:ℝ)/4)^2)
      have hAdd := mul_le_mul_of_nonneg_left h1 (sq_nonneg (v:ℝ))
      dsimp [V,C]
      nlinarith only [hM,hAdd]
    have hpHi : p≤2*x^(sharedCutEta-1/2) := by
      rw [Real.rpow_sub hx,←mul_div_assoc]
      exact hco.2.1
    have hInv := t4_cut_benchmark_inverse_pow hn k
    have hPInv : (p^k)⁻¹≤3^k*x^(k:ℝ) := by
      have hh : x^(-(1/2:ℝ))≤p :=
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hco.1
      have h := inv_anti₀ (Real.rpow_pos_of_pos hx _) hh
      rw [←Real.rpow_neg hx.le,neg_neg] at h
      rw [←inv_pow]
      refine (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) h _).trans ?_
      rw [←Real.rpow_natCast (x^(1/2:ℝ)),←Real.rpow_mul hx.le]
      have hExp : (1/2:ℝ)*(k:ℝ)≤(k:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
      have hThree : (1:ℝ)≤3^k := one_le_pow₀ (by norm_num : (1:ℝ)≤3)
      exact (Real.rpow_le_rpow_of_exponent_le hx1 hExp).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hThree (Real.rpow_nonneg hx.le (k:ℝ)))
    have hNorm : t4CutError a q k v n/(t4CutBase n)^k =
        (k:ℝ)^2*S*(x^(-q)+p*V)*(Q^k)⁻¹ := by
      change (k:ℝ)^2*(x^(-q)*S*p^k+S*p^(k+1)*V)/(p*Q)^k=_
      rw [mul_pow,pow_succ]
      field_simp [hp.ne',hQ.ne']
      ring
    rw [hNorm]
    refine ⟨by positivity,?_,?_,?_,?_,?_⟩
    · have hPv := mul_le_mul hpHi hV hVn (by positivity)
      have hSum : (x^(-q)+p*V)*(Q^k)⁻¹ ≤
          (x^(-q)+(2*x^(sharedCutEta-1/2))*(C*x^(54*sharedCutEta)))*
            (3^k*x^(sharedCutEta*(k:ℝ))) :=
        mul_le_mul (add_le_add_right hPv _) hInv (by positivity) (by positivity)
      have hEq : (x^(-q)+(2*x^(sharedCutEta-1/2))*(C*x^(54*sharedCutEta)))*
            (3^k*x^(sharedCutEta*(k:ℝ))) =
          3^k*x^(-q+sharedCutEta*(k:ℝ))+2*C*3^k*x^(((k:ℝ)+55)*sharedCutEta-1/2) := by
        rw [Real.rpow_add hx]
        rw [show ((k:ℝ)+55)*sharedCutEta-1/2=(sharedCutEta-1/2)+(54*sharedCutEta) + sharedCutEta*(k:ℝ) by ring]
        rw [Real.rpow_add hx,Real.rpow_add hx]
        ring
      have hh := mul_le_mul_of_nonneg_left ((hSum.trans_eq hEq)) (show 0≤(k:ℝ)^2*S by positivity)
      convert hh using 1 <;> (dsimp [S,x]; ring)
    · change 0≤5*x^(-q)/(p*Q)^k
      positivity
    · have hI := t4_terminal_scale_inverse_pow hn k
      unfold t4CutBase t4CutP
      rw [div_eq_mul_inv]
      have hh := mul_le_mul_of_nonneg_left hI (show 0≤5*x^(-q) by positivity)
      rw [Real.rpow_add hx]
      convert hh using 1; (dsimp [S,x]; ring)
    · change 0≤5*x^(-q)/p^k
      positivity
    · rw [div_eq_mul_inv]
      have hh := mul_le_mul_of_nonneg_left hPInv (show 0≤5*x^(-q) by positivity)
      rw [Real.rpow_add hx]
      convert hh using 1; (dsimp [S,x]; ring)
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (hN.mono (fun _ h=>h.1)) (hN.mono (fun _ h=>h.2.1)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB3
      (hN.mono (fun _ h=>h.2.2.1)) (hN.mono (fun _ h=>h.2.2.2.1)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB3
      (hN.mono (fun _ h=>h.2.2.2.2.1)) (hN.mono (fun _ h=>h.2.2.2.2.2))⟩

end
end JSP960.BookPrivateCavity.SameM


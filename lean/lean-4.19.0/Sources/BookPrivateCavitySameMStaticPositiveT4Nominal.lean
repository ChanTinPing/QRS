module


public import BookPrivateCavitySameMStaticPositiveT4Endpoint
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival
open IntegerCut OffPathEnvelope Filter
open scoped Topology
noncomputable section

def t4Nominal (n : ℕ) : ℝ := (Real.sqrt (2*(n:ℝ)))⁻¹

theorem t4_benchmark_cut_correction {n : ℕ} {p D : ℝ} (hn : 0<n) (hp : 0<p) (hD : D=(n:ℝ)*p^2) :
    p*benchmark D 1 = t4Nominal n * Real.sqrt (1-(1+2*D)⁻¹) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hd : 0<D := hD ▸ mul_pos hn0 (sq_pos_of_pos hp)
  have hA : 0<(1+2*D) := by positivity
  have hB : 0≤1-(1+2*D)⁻¹ := by
    rw [sub_nonneg]
    simpa using inv_anti₀ (show (0:ℝ)<1 by norm_num) (show 1≤1+2*D by linarith)
  have hC : 0≤2*(n:ℝ) := by positivity
  have hQ : 0≤benchmark D 1 := (benchmark_pos hd.le (by norm_num)).le
  apply (sq_eq_sq₀ (mul_nonneg hp.le hQ) (by unfold t4Nominal; positivity)).mp
  rw [mul_pow,benchmark_sq hd.le (by norm_num),mul_pow,t4Nominal,inv_pow,
    Real.sq_sqrt hB,Real.sq_sqrt hC,mul_one]
  rw [hD] at hA ⊢
  field_simp [hn0.ne',hA.ne']
  ring

theorem t4_cut_scale_upper {n : ℕ} (hn : 12≤n) :
    scale (lowerCommonD n) ≤ 9*(n:ℝ)^(2*sharedCutEta) := by
  have hi := (integer_cut_polynomial_corridor (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn).2.2.2
  have hx0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hx : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  rw [←Real.rpow_natCast _ 2,←Real.rpow_mul hx0.le] at hi
  rw [show sharedCutEta*(↑(2:ℕ):ℝ)=2*sharedCutEta by push_cast; ring] at hi
  have hge : 1≤(n:ℝ)^(2*sharedCutEta) := Real.one_le_rpow hx (by norm_num [sharedCutEta])
  change lowerCommonD n≤_ at hi
  unfold scale
  linarith only [hi,hge]

theorem t4_cut_benchmark_inverse_pow {n : ℕ} (hn : 12≤n) (k : ℕ) :
    ((benchmark (lowerCommonD n) 1)^k)⁻¹ ≤ 3^k*(n:ℝ)^(sharedCutEta*(k:ℝ)) := by
  let x : ℝ := n
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<n by omega)
  have hLow := (integer_cut_polynomial_corridor (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn).2.2.1
  have hD : 0<lowerCommonD n := (Real.rpow_pos_of_pos hx _).trans_le hLow
  have he : Real.sqrt (scale (lowerCommonD n)) ≤ 3*x^sharedCutEta := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    calc
      _ ≤ 9*x^(2*sharedCutEta) := t4_cut_scale_upper hn
      _ = _ := by
        rw [mul_pow,←Real.rpow_natCast (x^sharedCutEta) 2,←Real.rpow_mul hx.le]
        congr 1
        · norm_num
        · congr 1; push_cast; ring
  unfold benchmark
  rw [inv_pow,inv_inv,mul_one]
  change (Real.sqrt (scale (lowerCommonD n)))^k ≤ _
  calc
    _ ≤ (3*x^sharedCutEta)^k := pow_le_pow_left₀ (Real.sqrt_nonneg _) he _
    _ = _ := by rw [mul_pow,←Real.rpow_natCast (x^sharedCutEta),←Real.rpow_mul hx.le]

theorem t4_benchmark_correction_limit :
    Tendsto (fun n : ℕ=>Real.sqrt (1-(1+2*lowerCommonD n)⁻¹)) atTop (𝓝 1) := by
  have hEta : 0<2*sharedCutEta := by norm_num [sharedCutEta]
  have hx := (tendsto_rpow_atTop hEta).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hD : Tendsto lowerCommonD atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hx
    filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
    exact (integer_cut_polynomial_corridor (show 0≤sharedCutEta by norm_num [sharedCutEta]) (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn).2.2.1
  have ha : Tendsto (fun n=>1+2*lowerCommonD n) atTop atTop :=
    tendsto_atTop_mono' _ (by
      filter_upwards [hD.eventually_ge_atTop 0] with n h
      linarith) hD
  have hh := tendsto_inv_atTop_zero.comp ha
  have h1 : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have he := (h1.sub hh).sqrt
  simpa only [sub_zero,Real.sqrt_one] using! he

theorem t4_terminal_scale_inverse_pow {n : ℕ} (hn : 12≤n) (k : ℕ) :
    ((actualFraction sharedCutEta n*benchmark (lowerCommonD n) 1)^k)⁻¹ ≤
       3^k*(n:ℝ)^((k:ℝ)) := by
  let x : ℝ := n
  let p := actualFraction sharedCutEta n
  let D := lowerCommonD n
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<n by omega)
  have hx1 : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤n by omega)
  have hco := integer_cut_polynomial_corridor (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn
  have hp0 : 0<p := (Real.rpow_pos_of_pos hx _).trans_le hco.1
  have hpLo : x^(-(1/2:ℝ))≤p :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [sharedCutEta])).trans hco.1
  have hpInv := inv_anti₀ (Real.rpow_pos_of_pos hx (-(1/2:ℝ))) hpLo
  rw [←Real.rpow_neg hx.le,neg_neg] at hpInv
  have hQ := t4_cut_benchmark_inverse_pow hn k
  change ((p*benchmark D 1)^k)⁻¹≤3^k*x^(k:ℝ)
  rw [mul_pow,mul_inv_rev]
  calc
    _ ≤ (3^k*x^(sharedCutEta*(k:ℝ)))*(x^(1/2:ℝ))^k := by
      apply mul_le_mul hQ _ (by positivity) (by positivity)
      rw [←inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hp0.le) hpInv _
    _ = 3^k*x^((sharedCutEta+1/2)*(k:ℝ)) := by
      rw [←Real.rpow_natCast (x^(1/2:ℝ)),←Real.rpow_mul hx.le,mul_assoc,←Real.rpow_add hx]
      congr 2
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by positivity)
      have he : sharedCutEta+1/2≤1 := by norm_num [sharedCutEta]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) k)

end
end JSP960.BookPrivateCavity.SameM


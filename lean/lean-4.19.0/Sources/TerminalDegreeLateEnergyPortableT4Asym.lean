module

public import TerminalDegreeLateEnergyPortableRisk
public import BookPrivateCavitySameMStaticPositiveT4Error
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival
open IntegerCut OffPathEnvelope SpreadFromGuard
open Filter Asymptotics
open scoped Topology
noncomputable section

def t4PortableP (η : ℝ) (n : ℕ) : ℝ := actualFraction η n
def t4PortableM (η : ℝ) (n : ℕ) : ℝ := lowerCommonM₀ n-3*(actualCut η n:ℝ)
def t4PortableB (η : ℝ) (a : ℝ) (k n : ℕ) : ℝ := 3*t4CutBeta a k n/t4PortableM η n
def t4PortableAlpha (η : ℝ) (a : ℝ) (k n : ℕ) : ℝ := t4CutBeta a k n/(1-t4PortableB η a k n)

theorem t4_portable_beta_log_limit {a η : ℝ} (ha : 0<a) (hη : 0<η) (hη1 : η≤1/2) (k : ℕ) :
    (∀ᶠ n : ℕ in atTop, t4PortableB η a k n≤1/2) ∧
    Tendsto (fun n=>t4PortableP η n ^ t4PortableAlpha η a k n / t4PortableP η n ^ k) atTop (𝓝 1) := by
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let δ (n : ℕ) := (n:ℝ)^(-a)
  have hδ := (tendsto_rpow_neg_atTop ha).comp hCast
  have hδ' := hδ.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hLog0 := (Real.tendsto_log_atTop.comp hCast).eventually_ge_atTop 1
  have hLogPower {b : ℝ} (hb : 0<b) :
      Tendsto (fun n : ℕ=>Real.log (n:ℝ)*(n:ℝ)^(-b)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop hb).tendsto_div_nhds_zero).comp hCast
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
    change Real.log (n:ℝ)/(n:ℝ)^b=_
    rw [Real.rpow_neg (by positivity),div_eq_mul_inv]
  have hBound : ∀ᶠ n : ℕ in atTop, 0≤δ n ∧ δ n≤1/2 ∧
      0≤t4PortableB η a k n ∧ t4PortableB η a k n≤9*(k:ℝ)*(n:ℝ)^(-(1/2:ℝ)) := by
    filter_upwards [hδ',eventually_ge_atTop (12:ℕ)] with n hδn hn
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hD0 : 0≤δ n := by positivity
    have hD1 : δ n≤1/2 := hδn.le
    have hm := (integer_cut_log_and_edges hη.le
      hη1 hn).1
    have hm' : 0<t4PortableM η n := (Real.rpow_pos_of_pos hn0 ((1:ℝ)/2)).trans_le hm
    have hBeta0 : 0≤t4CutBeta a k n := by
      change 0≤(k:ℝ)*((1+δ n)/(1-δ n))
      exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
    have hBeta3 : t4CutBeta a k n≤3*(k:ℝ) := by
      change (k:ℝ)*((1+δ n)/(1-δ n))≤3*(k:ℝ)
      rw [mul_comm 3]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith : 0<1-δ n)).mpr
        (by linarith)) (by positivity)
    refine ⟨hD0,hD1,div_nonneg (by positivity) hm'.le,?_⟩
    unfold t4PortableB
    calc
      _ ≤ (3*(3*(k:ℝ)))/t4PortableM η n := by gcongr
      _ ≤ _ := by
        rw [Real.rpow_neg hn0.le]
        have hg := div_le_div_of_nonneg_left (by positivity : 0≤3*(3*(k:ℝ)))
          (Real.rpow_pos_of_pos hn0 ((1:ℝ)/2)) hm
        exact hg.trans_eq (by ring)
  have hSmall := ((tendsto_rpow_neg_atTop (show 0<(1/2:ℝ) by norm_num)).comp hCast).const_mul (9*(k:ℝ))
  rw [mul_zero] at hSmall
  have hBtiny : ∀ᶠ n : ℕ in atTop, t4PortableB η a k n≤1/2 := by
    filter_upwards [hBound,hSmall.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n h h'
    exact h.2.2.2.trans (le_of_lt h')
  have hα : ∀ᶠ n : ℕ in atTop,
      0≤t4PortableAlpha η a k n-(k:ℝ) ∧ t4PortableAlpha η a k n-(k:ℝ)≤
         8*(k:ℝ)*(δ n + 9*(k:ℝ)*(n:ℝ)^(-(1/2:ℝ))) := by
    filter_upwards [hBound,hBtiny] with n hn hB1
    have hD1 : 0<1-δ n := by linarith only [hn.2.1]
    have hB : 0<1-t4PortableB η a k n := by linarith only [hB1]
    let b := t4PortableB η a k n
    have hB0 : 0≤b := hn.2.2.1
    have hB2 : b≤1/2 := hB1
    have hNum : 0≤2*δ n+b-δ n*b := by
      nlinarith only [hn.1,hB0,mul_nonneg hn.1 (show 0≤1-b by linarith)]
    have hDen : 1/4 ≤ (1-δ n)*(1-b) := by
      have hd : 1/2≤1-δ n := by linarith only [hn.2.1]
      have hb : 1/2≤1-b := by linarith
      have hh := mul_le_mul hd hb (by norm_num : (0:ℝ)≤1/2) hD1.le
      linarith only [hh]
    have he : t4PortableAlpha η a k n-(k:ℝ)=(k:ℝ)*(2*δ n+b-δ n*b)/((1-δ n)*(1-b)) := by
      change (k:ℝ)*((1+δ n)/(1-δ n))/(1-b)-(k:ℝ)=_
      have hb : 1-b ≠ 0 := hB.ne'
      field_simp [hD1.ne', hb]
      ring
    rw [he]
    refine ⟨div_nonneg (by positivity) (by positivity),?_⟩
    calc
      _ ≤ (k:ℝ)*(2*δ n+b-δ n*b)/(1/4) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hDen
      _ ≤ 8*(k:ℝ)*(δ n+b) := by
        have hh : 2*δ n+b-δ n*b≤2*(δ n+b) := by nlinarith only [hB0,mul_nonneg hn.1 hB0]
        have hh' := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) k)
        linarith only [hh']
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hn.2.2.2 _) (by positivity)
  have hVal : Tendsto (fun n=>Real.log (t4PortableP η n)*(t4PortableAlpha η a k n-(k:ℝ))) atTop (𝓝 0) := by
    have hA := (hLogPower ha).add ((hLogPower (by norm_num : (0:ℝ)<1/2)).const_mul (9*(k:ℝ)))
    have hW := hA.const_mul (8*(k:ℝ))
    simp only [mul_zero,add_zero] at hW
    have hSigned : ∀ᶠ n : ℕ in atTop,
        -(8*(k:ℝ)*(Real.log (n:ℝ)*(n:ℝ)^(-a)+9*(k:ℝ)*(Real.log (n:ℝ)*(n:ℝ)^(-(1/2:ℝ))))) ≤
        Real.log (t4PortableP η n)*(t4PortableAlpha η a k n-(k:ℝ)) ∧
        Real.log (t4PortableP η n)*(t4PortableAlpha η a k n-(k:ℝ)) ≤ 0 := by
      filter_upwards [hα,eventually_ge_atTop (12:ℕ),hLog0] with n hn hN hL
      change 1≤Real.log (n:ℝ) at hL
      have hGeom := integer_cut_log_and_edges hη.le
        hη1 hN
      have hPosM : 0<t4PortableM η n := (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _).trans_le hGeom.1
      have hPosM0 : 0<lowerCommonM₀ n := by dsimp [lowerCommonM₀]; exact_mod_cast Nat.choose_pos (show 2≤n by omega)
      have hlogeq : Real.log (t4PortableP η n)=Real.log (t4PortableM η n)-Real.log (lowerCommonM₀ n) := by
        change Real.log (t4PortableM η n/lowerCommonM₀ n)=_
        exact Real.log_div hPosM.ne' hPosM0.ne'
      have hLogNon : Real.log (t4PortableP η n)≤0 := by
        rw [hlogeq]; exact sub_nonpos.mpr (sub_nonneg.mp hGeom.2.1)
      have hLogLen : -(Real.log (t4PortableP η n))≤Real.log (n:ℝ) := by
        rw [hlogeq]
        have hh := hGeom.2.2
        change Real.log (lowerCommonM₀ n)-Real.log (t4PortableM η n)≤(1:ℝ)/2*Real.log (n:ℝ) at hh
        linarith only [hh,hL]
      refine ⟨?_,mul_nonpos_of_nonpos_of_nonneg hLogNon hn.1⟩
      have hh := mul_le_mul hLogLen hn.2 hn.1 (by linarith : 0≤Real.log (n:ℝ))
      have hEq : Real.log (n:ℝ)*(8*(k:ℝ)*(δ n + 9*(k:ℝ)*(n:ℝ)^(-(1/2:ℝ)))) =
          8*(k:ℝ)*(Real.log (n:ℝ)*(n:ℝ)^(-a)+9*(k:ℝ)*(Real.log (n:ℝ)*(n:ℝ)^(-(1/2:ℝ)))) := by dsimp [δ]; ring
      rw [hEq,neg_mul] at hh
      linarith only [hh]
    have hN := hW.neg
    rw [neg_zero] at hN
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hN tendsto_const_nhds
      (hSigned.mono (fun _ h=>h.1)) (hSigned.mono (fun _ h=>h.2))
  refine ⟨hBtiny,?_⟩
  have hL := Real.continuous_exp.continuousAt.tendsto.comp hVal
  rw [Real.exp_zero] at hL
  refine hL.congr' ?_
  filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
  have hGeom := integer_cut_polynomial_corridor hη.le
    hη1 hn
  have hp : 0<t4PortableP η n := (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _).trans_le hGeom.1
  change Real.exp (Real.log (t4PortableP η n)*(t4PortableAlpha η a k n-(k:ℝ)))=_
  rw [←Real.rpow_def_of_pos hp,Real.rpow_sub hp,Real.rpow_natCast]
theorem t4_portable_scale_upper {η : ℝ} (hη : 0<η) (hη1 : η≤1/2) {n : ℕ} (hn : 12≤n) :
    scale (actualCodegreeTarget η n) ≤ 9*(n:ℝ)^(2*η) := by
  have hi := (integer_cut_polynomial_corridor hη.le
    hη1 hn).2.2.2
  have hx0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hx : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  rw [←Real.rpow_natCast _ 2,←Real.rpow_mul hx0.le] at hi
  rw [show η*(↑(2:ℕ):ℝ)=2*η by push_cast; ring] at hi
  have hge : 1≤(n:ℝ)^(2*η) := Real.one_le_rpow hx (by positivity)
  change actualCodegreeTarget η n≤_ at hi
  unfold scale
  linarith only [hi,hge]

theorem t4_portable_benchmark_inverse_pow {η : ℝ} (hη : 0<η) (hη1 : η≤1/2) {n : ℕ} (hn : 12≤n) (k : ℕ) :
    ((benchmark (actualCodegreeTarget η n) 1)^k)⁻¹ ≤ 3^k*(n:ℝ)^(η*(k:ℝ)) := by
  let x : ℝ := n
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<n by omega)
  have hLow := (integer_cut_polynomial_corridor hη.le
    hη1 hn).2.2.1
  have hD : 0<actualCodegreeTarget η n := (Real.rpow_pos_of_pos hx _).trans_le hLow
  have he : Real.sqrt (scale (actualCodegreeTarget η n)) ≤ 3*x^η := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    calc
      _ ≤ 9*x^(2*η) := t4_portable_scale_upper hη hη1 hn
      _ = _ := by
        rw [mul_pow,←Real.rpow_natCast (x^η) 2,←Real.rpow_mul hx.le]
        congr 1
        · norm_num
        · congr 1; push_cast; ring
  unfold benchmark
  rw [inv_pow,inv_inv,mul_one]
  change (Real.sqrt (scale (actualCodegreeTarget η n)))^k ≤ _
  calc
    _ ≤ (3*x^η)^k := pow_le_pow_left₀ (Real.sqrt_nonneg _) he _
    _ = _ := by rw [mul_pow,←Real.rpow_natCast (x^η),←Real.rpow_mul hx.le]

theorem t4_portable_benchmark_correction_limit {η : ℝ} (hη : 0<η) (hη1 : η≤1/2) :
    Tendsto (fun n : ℕ=>Real.sqrt (1-(1+2*actualCodegreeTarget η n)⁻¹)) atTop (𝓝 1) := by
  have hEta : 0<2*η := by positivity
  have hx := (tendsto_rpow_atTop hEta).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hD : Tendsto (actualCodegreeTarget η) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hx
    filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
    exact (integer_cut_polynomial_corridor hη.le hη1 hn).2.2.1
  have ha : Tendsto (fun n=>1+2*actualCodegreeTarget η n) atTop atTop :=
    tendsto_atTop_mono' _ (by
      filter_upwards [hD.eventually_ge_atTop 0] with n h
      linarith) hD
  have hh := tendsto_inv_atTop_zero.comp ha
  have h1 : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have he := (h1.sub hh).sqrt
  rw [sub_zero, Real.sqrt_one] at he
  exact he

theorem t4_portable_terminal_scale_inverse_pow {η : ℝ} (hη : 0<η) (hη1 : η≤1/2) {n : ℕ} (hn : 12≤n) (k : ℕ) :
    ((actualFraction η n*benchmark (actualCodegreeTarget η n) 1)^k)⁻¹ ≤
       3^k*(n:ℝ)^((k:ℝ)) := by
  let x : ℝ := n
  let p := actualFraction η n
  let D := actualCodegreeTarget η n
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<n by omega)
  have hx1 : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤n by omega)
  have hco := integer_cut_polynomial_corridor hη.le
    hη1 hn
  have hp0 : 0<p := (Real.rpow_pos_of_pos hx _).trans_le hco.1
  have hpLo : x^(-(1/2:ℝ))≤p :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hco.1
  have hpInv := inv_anti₀ (Real.rpow_pos_of_pos hx (-(1/2:ℝ))) hpLo
  rw [←Real.rpow_neg hx.le,neg_neg] at hpInv
  have hQ := t4_portable_benchmark_inverse_pow hη hη1 hn k
  change ((p*benchmark D 1)^k)⁻¹≤3^k*x^(k:ℝ)
  rw [mul_pow,mul_inv_rev]
  calc
    _ ≤ (3^k*x^(η*(k:ℝ)))*(x^(1/2:ℝ))^k := by
      apply mul_le_mul hQ _ (by positivity) (by positivity)
      rw [←inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hp0.le) hpInv _
    _ = 3^k*x^((η+1/2)*(k:ℝ)) := by
      rw [←Real.rpow_natCast (x^(1/2:ℝ)),←Real.rpow_mul hx.le,mul_assoc,←Real.rpow_add hx]
      congr 2
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by positivity)
      have he : η+1/2≤1 := by linarith
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) k)


def t4PortableBase (η : ℝ) (n : ℕ) : ℝ := t4PortableP η n*benchmark (actualCodegreeTarget η n) 1
set_option linter.unnecessarySeqFocus false in
theorem t4_portable_errors_tend_zero {a η : ℝ} (ha : 0<a) (hη : 0<η) (hη1 : η≤1/2) (q : ℝ) (hq : 0≤q) (k v : ℕ)
    (hqk : (k:ℝ)<q) (hkη : ((k:ℝ)+55)*η<1/2) :
    Tendsto (fun n => lateDegreePortableError η a q k v n/(t4PortableBase η n)^k) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => 5*(n:ℝ)^(-q)/(t4PortableBase η n)^k) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => 5*(n:ℝ)^(-q)/(t4PortableP η n)^k) atTop (𝓝 0) := by
  let C := (v:ℝ)^2+16*((v:ℝ)+4)/((3:ℝ)/4)^2*9^27
  have hC : 0≤C := by dsimp [C]; positivity
  have hηUp : η≤1 := by linarith
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow {b : ℝ} (hb : b<0) : Tendsto (fun n : ℕ=>(n:ℝ)^b) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0< -b by linarith)).comp hCast
    simpa only [neg_neg, Function.comp_def] using h
  have h1 := (hpow (show -q+η*(k:ℝ)<0 from by
    have h := mul_le_mul_of_nonneg_right hηUp (Nat.cast_nonneg (α:=ℝ) k)
    linarith)).const_mul (3^k:ℝ)
  have h2 := (hpow (show ((k:ℝ)+55)*η-1/2<0 by linarith)).const_mul (2*C*3^k)
  have hB := ((h1.add h2).mul (t4_arbitrary_cut_spread_limit ha hη hη1 q hq k).2).const_mul ((k:ℝ)^2)
  have hB3 := (hpow (show -q+(k:ℝ)<0 by linarith)).const_mul (5*3^k:ℝ)
  simp only [mul_zero,add_zero,zero_mul] at hB hB3
  have hN : ∀ᶠ n : ℕ in atTop,
      0≤lateDegreePortableError η a q k v n/(t4PortableBase η n)^k ∧
      lateDegreePortableError η a q k v n/(t4PortableBase η n)^k ≤
        (k:ℝ)^2*((3^k*(n:ℝ)^(-q+η*(k:ℝ))+
          2*C*3^k*(n:ℝ)^(((k:ℝ)+55)*η-1/2))*lateDegreePortableSpread η a q k n) ∧
      0≤5*(n:ℝ)^(-q)/(t4PortableBase η n)^k ∧
      5*(n:ℝ)^(-q)/(t4PortableBase η n)^k ≤ (5*3^k)*(n:ℝ)^(-q+(k:ℝ)) ∧
      0≤5*(n:ℝ)^(-q)/(t4PortableP η n)^k ∧
      5*(n:ℝ)^(-q)/(t4PortableP η n)^k ≤ (5*3^k)*(n:ℝ)^(-q+(k:ℝ)) := by
    filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
    let x : ℝ := n
    let p := t4PortableP η n
    let D := actualCodegreeTarget η n
    let Q := benchmark D 1
    let S := lateDegreePortableSpread η a q k n
    let V := (v:ℝ)^2+16*((v:ℝ)+4)/((3:ℝ)/4)^2*(scale D)^27
    have hx1 : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤n by omega)
    have hx : 0<x := by linarith
    have hco := integer_cut_polynomial_corridor hη.le hη1 hn
    have hp : 0<p := (Real.rpow_pos_of_pos hx _).trans_le hco.1
    have hD : 0<D := (Real.rpow_pos_of_pos hx _).trans_le hco.2.2.1
    have hQ : 0<Q := benchmark_pos hD.le (by norm_num)
    have hS : 0≤S := Real.exp_nonneg _
    have hVn : 0≤V := by
      have h0 := scale_pos hD.le
      dsimp [V]
      positivity
    have hV : V≤C*x^(54*η) := by
      have h0 := scale_pos hD.le
      have h1 : 1≤x^(54*η) := Real.one_le_rpow hx1 (by positivity)
      have hSc := pow_le_pow_left₀ h0.le (t4_portable_scale_upper hη hη1 hn) (27:ℕ)
      have hEq : (9*x^(2*η))^(27:ℕ) = 9^(27:ℕ)*x^(54*η) := by
        rw [mul_pow,←Real.rpow_natCast (x^(2*η)),←Real.rpow_mul hx.le]
        congr 2
        push_cast
        ring
      change _≤(9*x^(2*η))^(27:ℕ) at hSc
      rw [hEq] at hSc
      have hM := mul_le_mul_of_nonneg_left hSc
        (by positivity : 0≤(16*((v:ℝ)+4))/((3:ℝ)/4)^2)
      have hAdd := mul_le_mul_of_nonneg_left h1 (sq_nonneg (v:ℝ))
      dsimp [V,C]
      nlinarith only [hM,hAdd]
    have hpHi : p≤2*x^(η-1/2) := by
      rw [Real.rpow_sub hx,←mul_div_assoc]
      exact hco.2.1
    have hInv := t4_portable_benchmark_inverse_pow hη hη1 hn k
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
    have hNorm : lateDegreePortableError η a q k v n/(t4PortableBase η n)^k =
        (k:ℝ)^2*S*(x^(-q)+p*V)*(Q^k)⁻¹ := by
      change (k:ℝ)^2*(x^(-q)*S*p^k+S*p^(k+1)*V)/(p*Q)^k=_
      rw [mul_pow,pow_succ]
      field_simp [hp.ne',hQ.ne']
      ring
    rw [hNorm]
    refine ⟨by positivity,?_,?_,?_,?_,?_⟩
    · have hPv := mul_le_mul hpHi hV hVn (by positivity)
      have hSum : (x^(-q)+p*V)*(Q^k)⁻¹ ≤
          (x^(-q)+(2*x^(η-1/2))*(C*x^(54*η)))*
            (3^k*x^(η*(k:ℝ))) :=
        mul_le_mul (add_le_add_right hPv _) hInv (by positivity) (by positivity)
      have hEq : (x^(-q)+(2*x^(η-1/2))*(C*x^(54*η)))*
            (3^k*x^(η*(k:ℝ))) =
          3^k*x^(-q+η*(k:ℝ))+2*C*3^k*x^(((k:ℝ)+55)*η-1/2) := by
        rw [Real.rpow_add hx]
        rw [show ((k:ℝ)+55)*η-1/2=(η-1/2)+(54*η) + η*(k:ℝ) by ring]
        rw [Real.rpow_add hx,Real.rpow_add hx]
        ring
      have hh := mul_le_mul_of_nonneg_left ((hSum.trans_eq hEq)) (show 0≤(k:ℝ)^2*S by positivity)
      convert hh using 1 <;> (dsimp [S,x]; ring)
    · change 0≤5*x^(-q)/(p*Q)^k
      positivity
    · have hI := t4_portable_terminal_scale_inverse_pow hη hη1 hn k
      rw [div_eq_mul_inv]
      have hh := mul_le_mul_of_nonneg_left hI (show 0≤5*x^(-q) by positivity)
      rw [Real.rpow_add hx]
      exact hh.trans_eq (by ring)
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

#print axioms t4_portable_beta_log_limit
#print axioms t4_portable_errors_tend_zero
end
end JSP960.BookPrivateCavity.SameM

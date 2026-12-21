module

public import TerminalDegreePrivateAbortMass
public import BookPrivateCavityBFLTriangleActual
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive

open Filter Topology
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM
open JSP960.BookSingleSurvival.OffPathEnvelope
open scoped Topology
noncomputable section

def nativeDegreeJ (D : ℝ) : ℕ := ⌈D ^ (11:ℕ)⌉₊
def nativeDegreeTrials (D : ℝ) : ℕ := ⌈D ^ (2:ℕ)⌉₊
def nativeDegreeMenu (D : ℝ) : ℕ := ⌊2*D⌋₊
def nativeDegreeHistory (D : ℝ) : ℕ :=
  3 * nativeDegreeTrials D * ((nativeDegreeJ D + 1) * (2 * nativeDegreeMenu D))

private theorem power_drop {x : ℝ} (hx : 1≤x) {a b : ℕ} (hab : a+1≤b) :
    x^a * (x^b)⁻¹ ≤ x⁻¹ := by
  have hp : 0<x := by linarith
  rw [←div_eq_mul_inv]
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  rw [←div_eq_inv_mul]
  apply (le_div_iff₀ hp).mpr
  rw [←pow_succ]
  exact pow_le_pow_right₀ hx hab

theorem native_degree_plan_counts {D : ℝ} (hD : 1≤D) :
    D^11≤nativeDegreeJ D ∧ D^2≤nativeDegreeTrials D ∧
    (nativeDegreeHistory D:ℝ)≤72*D^14 := by
  have h0 : 0≤D := by linarith
  have hJ : D^11≤nativeDegreeJ D := Nat.le_ceil _
  have hR : D^2≤nativeDegreeTrials D := Nat.le_ceil _
  refine ⟨hJ,hR,?_⟩
  have hJ' : ((nativeDegreeJ D:ℝ)+1)≤3*D^11 := by
    have a : (nativeDegreeJ D:ℝ)<D^11+1 := Nat.ceil_lt_add_one (pow_nonneg h0 _)
    have b : 1≤D^11 := one_le_pow₀ hD
    linarith
  have hR' : (nativeDegreeTrials D:ℝ)≤2*D^2 := by
    have a : (nativeDegreeTrials D:ℝ)<D^2+1 := Nat.ceil_lt_add_one (pow_nonneg h0 _)
    have b : 1≤D^2 := one_le_pow₀ hD
    linarith
  have hM : (nativeDegreeMenu D:ℝ)≤2*D := Nat.floor_le (by positivity)
  unfold nativeDegreeHistory
  push_cast
  calc
    3*(nativeDegreeTrials D:ℝ)*(((nativeDegreeJ D:ℝ)+1)*(2*(nativeDegreeMenu D:ℝ)))
      ≤ 3*(2*D^2)*((3*D^11)*(2*(2*D))) := by gcongr
    _ = 72*D^14 := by ring


private theorem mixed_drop {x D : ℝ} (hx : 1≤x) (hD : 0≤D)
    (hhi : D≤4*x^2) {t a : ℕ} (ha : t+2*a+1≤100) :
    x^t * D^a * (x^100)⁻¹ ≤ (4:ℝ)^a * x⁻¹ := by
  have hpow : D^a ≤ (4:ℝ)^a*x^(2*a) := by
    calc
      D^a ≤ (4*x^2)^a := pow_le_pow_left₀ hD hhi _
      _ = _ := by rw [mul_pow, pow_mul]
  calc
    x^t*D^a*(x^100)⁻¹ ≤ x^t*((4:ℝ)^a*x^(2*a))*(x^100)⁻¹ := by gcongr
    _ = (4:ℝ)^a*(x^(t+2*a)*(x^100)⁻¹) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (power_drop hx ha) (by positivity)

private theorem inverse_drop {x D : ℝ} (hx : 1≤x) (hlo : x^2≤D)
    {t a : ℕ} (ha : t+1≤2*a) :
    x^t*(D^a)⁻¹ ≤ x⁻¹ := by
  have hx0 : 0<x := by linarith
  have hD0 : 0<D := (pow_pos hx0 _).trans_le hlo
  have hi : (D^a)⁻¹ ≤ (x^(2*a))⁻¹ := by
    apply (inv_le_inv₀ (pow_pos hD0 _) (pow_pos hx0 _)).mpr
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hx0.le _) hlo _
  exact (mul_le_mul_of_nonneg_left hi (pow_nonneg hx0.le _)).trans (power_drop hx ha)

private theorem cancel_inv_pow {D : ℝ} (hD : D ≠ 0) (a b : ℕ) :
    D^a * (D^(a+b))⁻¹ = (D^b)⁻¹ := by
  rw [pow_add, mul_inv_rev]
  have h : D^a ≠ 0 := pow_ne_zero _ hD
  field_simp
  ring

def nativeDegreeAbortConstant : ℝ :=
  144 * 4^15 + 2*3^7 + 2*60^152*3^15*(2*4^16+1) +
    144*54^150*3^7*(4^22+1)

/-- A deliberately loose common numerical envelope. All scheduler choices and the
historical label bound are the literal rounded quantities. -/
theorem native_degree_abort_bound {N : ℕ} {σ D d x : ℝ}
    (hx : 1≤x) (hlo : x^2≤D) (hhi : D≤4*x^2)
    (hp : 0≤t4CutP N) (hp' : t4CutP N≤(x^100)⁻¹)
    (hσ : (N:ℝ)^σ≤x) (hd : x^100≤d) :
    2*D*degreeAbortCost N 50 (nativeDegreeJ D) (nativeDegreeHistory D) σ D d
      ≤ nativeDegreeAbortConstant*x⁻¹ := by
  have hx0 : 0<x := by linarith
  have hD : 1≤D := (one_le_pow₀ hx).trans hlo
  have hD0 : 0<D := by linarith
  have hd0 : 0<d := (pow_pos hx0 _).trans_le hd
  have hs : scale D≤3*D := by unfold scale; linarith
  have hs0 : 0≤scale D := (scale_pos hD0.le).le
  have hJ : D^11≤(nativeDegreeJ D:ℝ)+1 := by
    have h := (native_degree_plan_counts hD).1
    linarith
  have hR := (native_degree_plan_counts hD).2.2
  have hiD : d⁻¹ ≤ (x^100)⁻¹ := (inv_le_inv₀ hd0 (pow_pos hx0 _)).mpr hd
  have hiJ : ((nativeDegreeJ D:ℝ)+1)⁻¹≤(D^11)⁻¹ := by
    apply (inv_le_inv₀ (by positivity) (pow_pos hD0 _)).mpr hJ
  have hm15 : D^15*(x^100)⁻¹ ≤ (4:ℝ)^15*x⁻¹ := by
    simpa only [pow_zero,one_mul] using mixed_drop hx hD0.le hhi (t:=0) (a:=15) (by decide)
  have hm16 : x*D^16*(x^100)⁻¹ ≤ (4:ℝ)^16*x⁻¹ := by
    simpa only [pow_one] using mixed_drop hx hD0.le hhi (t:=1) (a:=16) (by decide)
  have hm22 : x*D^22*(x^100)⁻¹ ≤ (4:ℝ)^22*x⁻¹ := by
    simpa only [pow_one] using mixed_drop hx hD0.le hhi (t:=1) (a:=22) (by decide)
  have hD3 : (D^3)⁻¹≤x⁻¹ := by
    simpa only [pow_zero,one_mul] using inverse_drop hx hlo (t:=0) (a:=3) (by decide)
  have hD34 : x*(D^34)⁻¹ ≤ x⁻¹ := by
    simpa only [pow_one] using inverse_drop hx hlo (t:=1) (a:=34) (by decide)
  have hD28 : x*(D^28)⁻¹ ≤ x⁻¹ := by
    simpa only [pow_one] using inverse_drop hx hlo (t:=1) (a:=28) (by decide)
  have h1 : 2*D*((nativeDegreeHistory D:ℝ)/d)≤(144 * 4^15)*x⁻¹ := by
    calc
      _ ≤ 2*D*((72*D^14)*(x^100)⁻¹) := by rw [div_eq_mul_inv]; gcongr
      _ = 144*(D^15*(x^100)⁻¹) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm15 (by positivity : 0≤(144:ℝ))
  have h2 : 2*D*((scale D)^7/((nativeDegreeJ D:ℝ)+1))≤(2*3^7)*x⁻¹ := by
    calc
      _ ≤ 2*D*((3*D)^7*(D^11)⁻¹) := by rw [div_eq_mul_inv]; gcongr
      _ = (2*3^7)*(D^8*(D^11)⁻¹) := by ring
      _ = (2*3^7)*(D^3)⁻¹ := by rw [cancel_inv_pow hD0.ne' 8 3]
      _ ≤ _ := by gcongr
  have h3 : 2*D*degreeInternalCost N 50 σ D≤(2*60^152*3^15*(2*4^16+1))*x⁻¹ := by
    unfold degreeInternalCost
    calc
      _ ≤ 2*D*((60:ℝ)^152*x*(2*(x^100)⁻¹+(D^50)⁻¹)*(3*D)^15) := by
        change 2*D*((10+50:ℝ)^152*(N:ℝ)^σ*(2*t4CutP N+(D^50)⁻¹)*(scale D)^15) ≤ _
        norm_num only [show (10+50:ℝ)=60 by norm_num]
        gcongr
      _ = (2*60^152*3^15)*(2*(x*D^16*(x^100)⁻¹)+x*(D^16*(D^50)⁻¹)) := by ring
      _ = (2*60^152*3^15)*(2*(x*D^16*(x^100)⁻¹)+x*(D^34)⁻¹) := by
        rw [cancel_inv_pow hD0.ne' 16 34]
      _ ≤ (2*60^152*3^15)*(2*((4:ℝ)^16*x⁻¹)+x⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hm16 (by positivity)) hD34
      _ = _ := by ring
  have h4 : 2*D*((nativeDegreeHistory D:ℝ)*degreeSingleOldCost N 50 σ D d)
      ≤ (144*54^150*3^7*(4^22+1))*x⁻¹ := by
    unfold degreeSingleOldCost
    calc
      _ ≤ 2*D*((72*D^14)*((54:ℝ)^150*x*((x^100)⁻¹+(D^50)⁻¹)*(3*D)^7)) := by
        change 2*D*((nativeDegreeHistory D:ℝ)*((4+50:ℝ)^150*(N:ℝ)^σ*
          (d⁻¹+(D^50)⁻¹)*(scale D)^7)) ≤ _
        norm_num only [show (4+50:ℝ)=54 by norm_num]
        gcongr
      _ = (144*54^150*3^7)*(x*D^22*(x^100)⁻¹+x*(D^22*(D^50)⁻¹)) := by ring
      _ = (144*54^150*3^7)*(x*D^22*(x^100)⁻¹+x*(D^28)⁻¹) := by
        rw [cancel_inv_pow hD0.ne' 22 28]
      _ ≤ (144*54^150*3^7)*((4:ℝ)^22*x⁻¹+x⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add hm22 hD28
      _ = _ := by ring
  unfold degreeAbortCost nativeDegreeAbortConstant
  linarith only [h1,h2,h3,h4]


theorem native_degree_benchmark_lower {D : ℝ} (hD : 1≤D) :
    (2*D)⁻¹ ≤ benchmark D 1 := by
  have hD0 : 0<D := by linarith
  have h : 1+2*D≤(2*D)^2 := by nlinarith [sq_nonneg (D-1)]
  have hr : Real.sqrt (1+2*D)≤2*D := by
    have a := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by positivity)] at a
  unfold benchmark
  rw [mul_one]
  exact (inv_le_inv₀ (by positivity) (Real.sqrt_pos.2 (by positivity))).mpr hr

/-- A weak polynomial shrinking tolerance, compatible with the actual integer
handoff, both private calibration and the complete four-term abort budget. -/
theorem native_degree_actual_cut_margin {a : ℝ} (ha : 0<a)
    (haη : a≤sharedCutEta) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℝ, (N:ℝ)*t4CutP N/2≤d →
      3*(N:ℝ)^(-a/4)*benchmark (lowerCommonD N) 1 +
        degreeAbortCost N 50 (nativeDegreeJ (lowerCommonD N))
          (nativeDegreeHistory (lowerCommonD N)) (sharedCutEta/2) (lowerCommonD N) d
      < (N:ℝ)^(-a/8)*benchmark (lowerCommonD N) 1 := by
  let η := sharedCutEta
  have hη : 0<η := sharedCutEta_lower_admissible.1
  have hsmall : 101*η<(1:ℝ)/2 := by norm_num [η,sharedCutEta]
  have hη' : η≤1/2 := by linarith
  have hPevent := eventual_const_rpow_absorption (c:=2)
    (show η-1/2 < -(100*η) by linarith)
  have hdevent := eventual_const_rpow_absorption (c:=2)
    (show 100*η < 1+(η-1/2) by linarith)
  have hc₁ := eventual_const_rpow_absorption (c:=12)
    (show -a/4 < -a/8 by linarith)
  have hc₂ := eventual_const_rpow_absorption (c:=4*nativeDegreeAbortConstant)
    (show -η < -a/8 by linarith)
  filter_upwards [eventually_ge_atTop (12:ℕ),hPevent,hdevent,hc₁,hc₂] with N hN hpE hdE hc1 hc2
  intro d hd
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  let x := (N:ℝ)^η
  let D := lowerCommonD N
  let q := benchmark D 1
  obtain ⟨hpl,hpu,hDl,hDu⟩ := integer_cut_polynomial_corridor hη.le hη' hN
  have hx : 1≤x := Real.one_le_rpow hN1 hη.le
  have hx0 : 0<x := by linarith
  have hx2 : x^2=(N:ℝ)^(2*η) := by
    rw [←Real.rpow_mul_natCast hN0.le]; congr 1; push_cast; ring
  have hx100 : x^100=(N:ℝ)^(100*η) := by
    rw [←Real.rpow_mul_natCast hN0.le]; congr 1; push_cast; ring
  have hlo : x^2≤D := hx2 ▸ hDl
  have hhi : D≤4*x^2 := hDu
  have hD : 1≤D := (one_le_pow₀ hx).trans hlo
  have hD0 : 0<D := by linarith
  have hp0 : 0≤t4CutP N := (Real.rpow_nonneg hN0.le _).trans hpl
  have hp1 : t4CutP N≤(x^100)⁻¹ := by
    rw [hx100,←Real.rpow_neg hN0.le]
    change actualFraction η N≤_
    have hpu' : actualFraction η N≤2*(N:ℝ)^(η-1/2) := by
      rw [Real.rpow_sub hN0, ←mul_div_assoc]
      exact hpu
    exact hpu'.trans hpE
  have hd1 : x^100≤d := by
    calc
      x^100 ≤ (N:ℝ)*polynomialTarget η N/2 := by
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        rw [hx100,mul_comm,polynomialTarget]
        simpa only [Real.rpow_add hN0,Real.rpow_one] using hdE
      _ ≤ (N:ℝ)*t4CutP N/2 := by
        gcongr
        exact hpl
      _ ≤ d := hd
  have hσ : (N:ℝ)^(η/2)≤x := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hab := native_degree_abort_bound hx hlo hhi hp0 hp1 hσ hd1
  have hq0 : 0<q := benchmark_pos hD0.le (by positivity)
  have hq1 : 1≤(2*D)*q := by
    have b := mul_le_mul_of_nonneg_left (native_degree_benchmark_lower hD) (by positivity : 0≤2*D)
    simpa only [mul_inv_cancel₀ (by positivity : (2*D) ≠ 0)] using b
  have hd0 : 0<d := (pow_pos hx0 _).trans_le hd1
  have hcost0 : 0≤degreeAbortCost N 50 (nativeDegreeJ D) (nativeDegreeHistory D) (η/2) D d := by
    unfold degreeAbortCost degreeInternalCost degreeSingleOldCost
    have hs0 : 0≤scale D := (scale_pos hD0.le).le
    have hpD : 0≤2*t4CutP N+(D^50)⁻¹ := add_nonneg (mul_nonneg (by norm_num) hp0) (by positivity)
    have hnσ : 0≤(N:ℝ)^(η/2) := Real.rpow_nonneg hN0.le _
    have hA : 0≤(nativeDegreeHistory D:ℝ)/d := div_nonneg (Nat.cast_nonneg _) hd0.le
    have hB : 0≤(scale D)^7/((nativeDegreeJ D:ℝ)+1) := div_nonneg (pow_nonneg hs0 _) (by positivity)
    have hC := mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (show (0:ℝ)≤10+50 by norm_num) (3*50+2)) hnσ) hpD) (pow_nonneg hs0 15)
    have ho : 0≤d⁻¹+(D^50)⁻¹ := add_nonneg (inv_nonneg.mpr hd0.le) (inv_nonneg.mpr (pow_nonneg hD0.le _))
    have hE := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (nativeDegreeHistory D))
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (show (0:ℝ)≤4+50 by norm_num) (3*50)) hnσ) ho) (pow_nonneg hs0 7))
    exact add_nonneg (add_nonneg (add_nonneg hA hB) hC) hE
  have hcost := mul_le_mul_of_nonneg_right hq1 hcost0
  have ha3 : degreeAbortCost N 50 (nativeDegreeJ D) (nativeDegreeHistory D) (η/2) D d
      ≤ (N:ℝ)^(-a/8)*q/4 := by
    rw [show x⁻¹=(N:ℝ)^(-η) by exact (Real.rpow_neg hN0.le _).symm] at hab
    have hj : 4*(nativeDegreeAbortConstant*(N:ℝ)^(-η))≤(N:ℝ)^(-a/8) := by
      linarith only [hc2]
    have ht : (2*D)*degreeAbortCost N 50 (nativeDegreeJ D) (nativeDegreeHistory D)
        (η/2) D d ≤ (N:ℝ)^(-a/8)/4 := by linarith only [hab,hj]
    have htu := mul_le_mul_of_nonneg_left ht hq0.le
    linarith only [hcost,htu]
  have hcal : 3*(N:ℝ)^(-a/4)*q ≤ (N:ℝ)^(-a/8)*q/4 := by
    have g := mul_le_mul_of_nonneg_right hc1 hq0.le
    linarith only [g]
  have hpos : 0<(N:ℝ)^(-a/8)*q := mul_pos (Real.rpow_pos_of_pos hN0 _) hq0
  linarith only [ha3,hcal,hpos]

end
end JSP960.TerminalDegreeAdaptive

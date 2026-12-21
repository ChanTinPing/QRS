module

public import CriticalQueryActualLateNativeHoleDensityScales
public import Mathlib.Data.Complex.Exponential
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter JSP960.TerminalDegreeAdaptive
open scoped Topology
noncomputable section

theorem native_late_perron_power_budgets (j : ℕ) :
    let ρ : ℝ := 1/(100*((j:ℝ)+1))
    ∀ v : ℝ, 0≤v → v≤ρ →
    0<ρ ∧ ρ≤1 ∧ 3/4≤((1-ρ)/(1+2*v))^j ∧ (1+ρ)^j≤7/4 := by
  intro ρ v hv hvU
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have he : ρ*((j:ℝ)+1)=1/100 := by dsimp [ρ]; field_simp; ring
  have hρr : (j:ℝ)*ρ≤1/100 := by linarith only [he,hρ]
  have hρU : ρ≤1/100 := by linarith only [he,mul_nonneg (Nat.cast_nonneg j) hρ.le]
  have hρ1 : ρ≤1 := hρU.trans (by norm_num)
  have hFrac : 1-(ρ+2*v)≤(1-ρ)/(1+2*v) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [mul_nonneg (show 0≤ρ+2*v by positivity) hv]
  have hV : 0≤1-(ρ+2*v) := by linarith only [hρU,hvU]
  have hLow := (one_add_mul_le_pow (a:= -(ρ+2*v))
    (show (-2:ℝ)≤-(ρ+2*v) by linarith only [hρU,hvU]) j).trans
    (pow_le_pow_left₀ (by simpa only [sub_eq_add_neg] using hV)
      (by simpa only [sub_eq_add_neg] using hFrac) j)
  have hVm := mul_le_mul_of_nonneg_left hvU (Nat.cast_nonneg j : 0≤(j:ℝ))
  have h3 : 3/4≤((1-ρ)/(1+2*v))^j := by
    simp only [sub_eq_add_neg]
    nlinarith only [hLow,hVm,hρr]
  have hExp : (1+ρ)^j≤Real.exp ((j:ℝ)*ρ) := by
    rw [Real.exp_nat_mul]
    have he : 1+ρ≤Real.exp ρ := by simpa only [add_comm] using Real.add_one_le_exp ρ
    exact pow_le_pow_left₀ (by positivity) he j
  have hEx : Real.exp (1/100:ℝ)≤7/4 := by
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤1/100) (by norm_num)).trans
      (by norm_num)
  exact ⟨hρ,hρ1,h3,hExp.trans ((Real.exp_le_exp.mpr hρr).trans hEx)⟩

theorem native_hole_perron_spectral_cut :
    ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (d : ℝ) (h : ℕ),
    let R := √(n:ℝ)
    let L := √(nativeFIFOSpectralScale n)
    R/4≤d → h≤n → 2*L≤d/2 ∧ (6*(2*L/d)^2)^j*(h:ℝ)≤1/16 := by
  let β := nativeFIFOSpectralEta/3
  have hb : 0<β := div_pos nativeFIFOSpectralEta_pos (by norm_num)
  obtain ⟨j,hj⟩ := exists_nat_gt (2/β)
  have hjβ := (div_lt_iff₀ hb).mp hj
  have hx : 0<(j:ℝ)*β-1 := by linarith only [hjβ]
  have ev := (tendsto_rpow_neg_atTop hx).eventually
    (eventually_le_nhds (show (0:ℝ)<1/(16*(2496:ℝ)^j) by positivity))
  have ev' := tendsto_natCast_atTop_atTop.eventually ev
  refine ⟨j,?_⟩
  filter_upwards [ev',native_terminal_spectral_scale_small (1/16) (by norm_num),
    eventually_ge_atTop (1:ℕ)] with n hnP hL hn
  intro d h
  dsimp only
  intro hd hh
  let R := √(n:ℝ)
  let L := √(nativeFIFOSpectralScale n)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hR : 0<R := Real.sqrt_pos.mpr hn0
  have hd0 : 0<d := (by positivity : 0<R/4).trans_le hd
  have hLsq : L^2=(13/2)*(n:ℝ)*(n:ℝ)^(-β) := by
    unfold L
    rw [Real.sq_sqrt (nativeFIFOSpectralScale_nonneg n),nativeFIFOSpectralScale,
      show (nativeDegreeScale n)^2=(n:ℝ)/2 from Real.sq_sqrt (by positivity),
      ←Real.rpow_mul hn0.le]
    have he : -nativeFIFOSpectralEta*(1/3:ℝ)= -β := by dsimp [β]; ring
    rw [he]
    ring
  have hDsq : (n:ℝ)/16≤d^2 := by
    have hB := (sq_le_sq₀ (by positivity : 0≤R/4) hd0.le).mpr hd
    rw [div_pow,show R^2=(n:ℝ) from Real.sq_sqrt hn0.le] at hB
    norm_num at hB
    exact hB
  have hLow : 6*(2*L/d)^2≤2496*(n:ℝ)^(-β) := by
    rw [div_pow,mul_pow,←mul_div_assoc,hLsq]
    apply (div_le_iff₀ (sq_pos_of_pos hd0)).2
    have hB := mul_le_mul_of_nonneg_left hDsq (show 0≤2496*(n:ℝ)^(-β) by positivity)
    nlinarith only [hB]
  constructor
  · change 2*L≤d/2
    change L≤(1/16:ℝ)*R at hL
    linarith only [hL,hd]
  · change (6*(2*L/d)^2)^j*(h:ℝ)≤1/16
    have hh' : (h:ℝ)≤n := by exact_mod_cast hh
    have hN : (2496*(n:ℝ)^(-β))^j*(n:ℝ)≤1/16 := by
      rw [mul_pow,←Real.rpow_mul_natCast hn0.le,mul_assoc,←Real.rpow_add_one hn0.ne']
      have he : -β*(j:ℝ)+1= -((j:ℝ)*β-1) := by ring
      rw [he]
      exact (mul_le_mul_of_nonneg_left hnP (by positivity : (0:ℝ)≤2496^j)).trans_eq (by field_simp; ring)
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hLow j) hh' (Nat.cast_nonneg _)
      (by positivity)).trans hN

#print axioms native_late_perron_power_budgets
#print axioms native_hole_perron_spectral_cut
end
end JSP960.CriticalQuery.FixedSample

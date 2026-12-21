module

public import CriticalQueryActualLateNativeCyclicJanossyClosedVeto
public import CriticalQueryActualLateNativeLongCoreNumbers
@[expose] public section

/-! Quantitative choice of Bernoulli inflation for the .795 moving
subcritical Janossy veto, with R=√n of the original terminal host.
The elementary catalogue bound only needs Λ=O(R^.11). -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset
open scoped Topology Classical
noncomputable section

theorem native_eventual_power_domination (C a b : ℝ) (hab : a<b) :
    ∀ᶠ R : ℝ in atTop,C*R^a≤R^b := by
  have hA : Tendsto (fun R : ℝ=>R^(a-b)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (show 0<b-a by linarith)
  have hC : Tendsto (fun _ : ℝ=>C) atTop (𝓝 C) := tendsto_const_nhds
  have hh : Tendsto (fun R : ℝ=>C*R^(a-b)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hC.mul hA
  filter_upwards [(tendsto_order.mp hh).2 1 (by norm_num),eventually_ge_atTop (1:ℝ)] with R h hR
  have hR0 : 0<R := zero_lt_one.trans_le hR
  change C*R^(a-b)<1 at h
  rw [Real.rpow_sub hR0,←mul_div_assoc] at h
  simpa only [one_mul] using ((div_lt_iff₀ (Real.rpow_pos_of_pos hR0 b)).mp h).le

theorem native_0795_cyclic_veto_scalars (A C : ℝ) (hA : 0≤A) (hC : 0≤C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (V r T M : ℕ) (s D : ℝ),
      R^2/2≤(V:ℝ)→R/2≤(r:ℝ)→(r:ℝ)≤2*R→(T:ℝ)≤A*R^(41/100:ℝ)→
      (M:ℝ)≤2*R^(21/100:ℝ)→s≤2*R^(21/100:ℝ)→0≤D→D≤2*R→
      let x := R^(-2/5:ℝ)
      let v := 8/R
      let L := C*R^(11/100:ℝ)
      let ζ := R^(1/5:ℝ)/64
      x≤1/3 ∧ s+(T:ℝ)*D≤x*V ∧ (M:ℝ)*(3*x)≤1/2 ∧
      v≤1/2 ∧ ((r:ℝ)/V)*(1+3*x)≤v ∧
      L+ζ≤((r-T:ℕ):ℝ)*x^2/8 ∧
      (6*M*x+4*v^3)*L+Real.exp (-ζ)≤ε := by
  have h1 := native_eventual_power_domination 3 (-2/5) 0 (by norm_num)
  have h2 := native_eventual_power_domination 8 (21/100) (8/5) (by norm_num)
  have h3 := native_eventual_power_domination (8*A) (141/100) (8/5) (by norm_num)
  have h4 := native_eventual_power_domination 12 (-19/100) 0 (by norm_num)
  have h5 := native_eventual_power_domination (4*A) (41/100) 1 (by norm_num)
  have h6 := native_eventual_power_domination (64*C) (11/100) (1/5) (by norm_num)
  have h7 := native_eventual_power_domination (36*C/ε) (-2/25) 0 (by norm_num)
  have h8 := native_eventual_power_domination (6144*C/ε) (-289/100) 0 (by norm_num)
  have hE := JSP960.BookPrivateCavity.eventually_two_exp_rpow_le_rpow
    (show 0<(1/5:ℝ) by norm_num) 1
  filter_upwards [h1,h2,h3,h4,h5,h6,h7,h8,hE,
    eventually_ge_atTop (max 16 (3/ε))] with R h1 h2 h3 h4 h5 h6 h7 h8 hE hR
  intro V r T M s D hV hrL hrU hT hM hS hD hDU
  dsimp only
  let x := R^(-2/5:ℝ)
  let v := 8/R
  let L := C*R^(11/100:ℝ)
  let ζ := R^(1/5:ℝ)/64
  have hR16 : 16≤R := (le_max_left _ _).trans hR
  have hR0 : 0<R := by linarith
  have hx : 0≤x := by unfold x; positivity
  have hx1 : x≤1/3 := by
    rw [Real.rpow_zero] at h1
    change 3*x≤1 at h1
    linarith
  have hCap : (T:ℝ)*D≤2*A*R^(141/100:ℝ) := by
    have h := mul_le_mul hT hDU hD (by positivity)
    refine h.trans_eq ?_
    rw [show A*R^(41/100:ℝ)*(2*R)=2*A*(R^(41/100:ℝ)*R^(1:ℝ)) by rw [Real.rpow_one]; ring,
      ←Real.rpow_add hR0]
    norm_num
  have hX : x*(R^2/2)=R^(8/5:ℝ)/2 := by
    unfold x
    rw [show (R^2:ℝ)=R^(2:ℝ) by norm_num]
    rw [←mul_div_assoc,←Real.rpow_add hR0]
    norm_num
  have hCut : s+(T:ℝ)*D≤x*V := by
    refine (show s+(T:ℝ)*D≤x*(R^2/2) from ?_).trans (mul_le_mul_of_nonneg_left hV hx)
    rw [hX]
    linarith only [h2,h3,hCap,hS]
  have hMx : (M:ℝ)*x≤2*R^(-19/100:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hM hx).trans_eq ?_
    unfold x
    rw [mul_assoc,←Real.rpow_add hR0]
    norm_num
  have hSmall : (M:ℝ)*(3*x)≤1/2 := by
    rw [Real.rpow_zero] at h4
    linarith only [hMx,h4]
  have hV' : 0<(V:ℝ) := (by positivity : 0<R^2/2).trans_le hV
  have hQ : (r:ℝ)/V≤4/R := by
    refine (div_le_div_of_nonneg_right hrU hV'.le).trans ?_
    have h := div_le_div_of_nonneg_left (show 0≤2*R by positivity) (by positivity : 0<R^2/2) hV
    exact h.trans_eq (by field_simp; ring)
  have hSite : (r:ℝ)/V*(1+3*x)≤v := by
    have h := mul_le_mul hQ (show 1+3*x≤2 by linarith) (by positivity) (by positivity)
    exact h.trans_eq (by unfold v; ring)
  have hv : v≤1/2 := (div_le_iff₀ hR0).mpr (by linarith)
  have hrT : (T:ℝ)≤R/4 := by
    rw [Real.rpow_one] at h5
    linarith only [h5,hT]
  have hrTd : T≤r := by exact_mod_cast (show (T:ℝ)≤r by linarith only [hrL,hrT,hR0])
  have hx2 : x^2=R^(-4/5:ℝ) := by unfold x; rw [←Real.rpow_mul_natCast hR0.le]; norm_num
  have hQuota : R/4≤((r-T:ℕ):ℝ) := by rw [Nat.cast_sub hrTd]; linarith only [hrL,hrT]
  have hExp : L+ζ≤((r-T:ℕ):ℝ)*x^2/8 := by
    have h := mul_le_mul_of_nonneg_right hQuota (sq_nonneg x)
    have hE : R/4*R^(-4/5:ℝ)=R^(1/5:ℝ)/4 := by
      calc
        _ = (R^(1:ℝ)*R^(-4/5:ℝ))/4 := by rw [Real.rpow_one]; ring
        _ = _ := by rw [←Real.rpow_add hR0]; norm_num
    rw [hx2,hE] at h
    unfold L ζ
    rw [hx2]
    linarith only [h6,h]
  have hv3 : v^3=512*R^(-3:ℝ) := by
    unfold v
    rw [div_pow,div_eq_mul_inv,Real.rpow_neg hR0.le,
      show R^(3:ℝ)=R^(3:ℕ) from Real.rpow_natCast R 3]
    norm_num
  have hBill : (6*M*x+4*v^3)*L≤12*C*R^(-2/25:ℝ)+2048*C*R^(-289/100:ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show 6*M*x+4*v^3≤12*R^(-19/100:ℝ)+4*v^3 by
      linarith only [hMx]) (show 0≤L by unfold L; positivity)
    refine h.trans_eq ?_
    unfold L
    rw [hv3,add_mul]
    calc
      _ = 12*C*(R^(-19/100:ℝ)*R^(11/100:ℝ))+2048*C*(R^(-3:ℝ)*R^(11/100:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_add hR0,←Real.rpow_add hR0]; norm_num
  have hBill₁ : 12*C*R^(-2/25:ℝ)≤ε/3 := by
    rw [Real.rpow_zero] at h7
    have h := (div_le_iff₀ hε).mp (show (36*C*R^(-2/25:ℝ))/ε≤1 by
      simpa only [div_mul_eq_mul_div] using h7)
    linarith only [h]
  have hBill₂ : 2048*C*R^(-289/100:ℝ)≤ε/3 := by
    rw [Real.rpow_zero] at h8
    have h := (div_le_iff₀ hε).mp (show (6144*C*R^(-289/100:ℝ))/ε≤1 by
      simpa only [div_mul_eq_mul_div] using h8)
    linarith only [h]
  have hEn : Real.exp (-ζ)≤ε/3 := by
    have h' : R^(1/5:ℝ)/131072≤ζ := by
      unfold ζ
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    have h'' := Real.exp_le_exp.mpr (neg_le_neg h')
    have hEr : R^(-1:ℝ)≤ε/3 := by
      rw [Real.rpow_neg_one]
      have hH : 3/ε≤R := (le_max_right _ _).trans hR
      have hq := (div_le_iff₀ hε).mp hH
      rw [←one_div]
      exact (div_le_iff₀ hR0).mpr (by nlinarith only [hq])
    linarith only [h'',hEr,hE,Real.exp_nonneg (-(R^(1/5:ℝ)/131072))]
  refine ⟨hx1,hCut,hSmall,hv,hSite,hExp,?_⟩
  change (6*M*x+4*v^3)*L+Real.exp (-ζ)≤ε
  linarith only [hBill,hBill₁,hBill₂,hEn]

#print axioms native_0795_cyclic_veto_scalars
end
end JSP960.CriticalQuery.FixedSample


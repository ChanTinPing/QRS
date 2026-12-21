module

public import CriticalQueryActualLateNativeReferenceForestAtomLower
public import CriticalQueryActualLateNativeCyclicVetoNumbers0795
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter SimpleGraph Predictable Poissonization Reference
open scoped Classical Topology
noncomputable section

theorem native_0795_reference_atom_error
    (A ε : ℝ) (hA : 0≤A) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀ (r k M : ℕ) (q : ℝ), k≤r→R/2≤(r:ℝ) →
      ((r-k:ℕ):ℝ)≤A*R^(41/100:ℝ) →
      R^(21/100:ℝ)≤(M:ℝ) → 0≤q → R^(-41/200:ℝ)/128≤1-(r:ℝ)*q →
      let c := (r:ℝ)*q
      let s := ((r-k:ℕ):ℝ)
      let L := M-3
      let E := c*s*q/(1-q)+2/(k:ℝ)^2+(1/2+Real.exp (1/6))/(r:ℝ)+c^(L+4)/(1-c)
      3≤r ∧ 2≤k ∧ 3≤M ∧ E≤ε := by
  have hS := native_eventual_power_domination (4*A) (41/100) 1 (by norm_num)
  have hA1 := native_eventual_power_domination (16*A/ε) (-59/100) 0 (by norm_num)
  have hA2 := native_eventual_power_domination (128/ε) (-2) 0 (by norm_num)
  have hA3 := native_eventual_power_domination (8*(1/2+Real.exp (1/6))/ε) (-1) 0 (by norm_num)
  have hA4 := native_eventual_power_domination (4/ε) (-1) 0 (by norm_num)
  have hM := native_eventual_power_domination 3 0 (21/100) (by norm_num)
  filter_upwards [hS,hA1,hA2,hA3,hA4,hM,native_long_core_0795_numbers 1,
    eventually_ge_atTop (16:ℝ)] with R hS hA1 hA2 hA3 hA4 hM hTail hR
  intro r k M q hkr hr hs hm hq hδ
  dsimp only
  let c := (r:ℝ)*q
  let s := ((r-k:ℕ):ℝ)
  let L := M-3
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have hc : 0≤c := by unfold c; positivity
  have hδ0 : 0<1-c := (div_pos (Real.rpow_pos_of_pos hR0 _) (by norm_num)).trans_le hδ
  have hc1 : c≤1 := by linarith
  have hs' : s≤R/4 := by
    rw [Real.rpow_one] at hS
    change s≤A*R^(41/100:ℝ) at hs
    linarith only [hs,hS]
  have hK : R/4≤(k:ℝ) := by
    have he : s=(r:ℝ)-k := by unfold s; exact Nat.cast_sub hkr
    linarith only [hr,hs',he]
  have hr3 : 3≤r := by exact_mod_cast (show (3:ℝ)≤r by linarith only [hr,hR])
  have hk2 : 2≤k := by exact_mod_cast (show (2:ℝ)≤k by linarith only [hK,hR])
  have hm3 : 3≤M := by
    rw [Real.rpow_zero,mul_one] at hM
    exact_mod_cast hM.trans hm
  refine ⟨hr3,hk2,hm3,?_⟩
  have hqHi : q≤2/R := by
    apply (le_div_iff₀ hR0).mpr
    have h := mul_le_mul_of_nonneg_right hr hq
    change (r:ℝ)*q≤1 at hc1
    linarith only [h,hc1]
  have hqHalf : q≤1/2 := hqHi.trans (by
    apply (div_le_iff₀ hR0).mpr
    linarith)
  have hPart : c*s*q/(1-q)≤4*A*R^(-59/100:ℝ) := by
    have hD : 0<1-q := by linarith
    have hD' : 2*q*(1-q)≥q := by nlinarith only [mul_le_mul_of_nonneg_right hqHalf hq]
    have hC : c*s*q/(1-q)≤c*s*(2*q) := by
      apply (div_le_iff₀ hD).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hD' (show 0≤c*s by positivity)]
    refine hC.trans ?_
    have h01 : c*s≤A*R^(41/100:ℝ) :=
      (mul_le_mul_of_nonneg_right hc1 (show 0≤s by positivity)).trans (by simpa only [one_mul] using hs)
    have hq' : 2*q≤4/R := (mul_le_mul_of_nonneg_left hqHi (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
    refine (mul_le_mul h01 hq' (by positivity) (by positivity)).trans_eq ?_
    rw [show A*R^(41/100:ℝ)*(4/R)=4*A*(R^(41/100:ℝ)*R^(-1:ℝ)) by rw [Real.rpow_neg_one]; ring,
      ←Real.rpow_add hR0]
    norm_num
  have pay {x : ℝ} (h : 4*x/ε≤1) : x≤ε/4 := by
    have hh := (div_le_iff₀ hε).mp h
    linarith only [hh]
  have h1 : c*s*q/(1-q)≤ε/4 := hPart.trans (pay (by
    rw [Real.rpow_zero] at hA1
    convert hA1 using 1
    simp only [div_eq_mul_inv]
    ring))
  have h2 : 2/(k:ℝ)^2≤ε/4 := by
    have h := pow_le_pow_left₀ (show 0≤R/4 by positivity) hK 2
    have hk0 : 0<(k:ℝ) := by linarith
    have h' : 2/(k:ℝ)^2≤(32:ℝ)/R^2 := by
      rw [div_le_div_iff₀ (pow_pos hk0 _) (pow_pos hR0 _)]
      nlinarith only [h]
    refine h'.trans (pay ?_)
    rw [Real.rpow_zero,Real.rpow_neg hR0.le,Real.rpow_two] at hA2
    convert hA2 using 1
    simp only [div_eq_mul_inv]
    ring
  have h3 : (1/2+Real.exp (1/6))/(r:ℝ)≤ε/4 := by
    have h' : (1/2+Real.exp (1/6))/(r:ℝ)≤(1/2+Real.exp (1/6))/(R/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hr
    refine h'.trans (pay ?_)
    rw [Real.rpow_zero,Real.rpow_neg_one] at hA3
    convert hA3 using 1
    field_simp [hR0.ne',hε.ne']
    ring
  have h4 : c^(L+4)/(1-c)≤ε/4 := by
    have hh : L+4=M+1 := by unfold L; omega
    rw [hh]
    have hp := hTail M 1 c (by norm_num) (show (1:ℝ)≤R^2 by nlinarith) hm hc hδ
    simp only [one_mul] at hp
    refine hp.trans (pay ?_)
    rw [Real.rpow_zero] at hA4
    convert hA4 using 1
    simp only [div_eq_mul_inv]
    ring
  linarith only [h1,h2,h3,h4]

#print axioms native_0795_reference_atom_error
end
end JSP960.CriticalQuery.FixedSample

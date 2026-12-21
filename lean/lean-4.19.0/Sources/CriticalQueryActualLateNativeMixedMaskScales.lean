module

public import CriticalQueryActualLateNativeMixedMaskEndpoint
@[expose] public section

/-! Explicit sparse query bounds from the number of visible or hidden
physical pairs, whichever side is smaller. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable Filter
open scoped Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeMaskFootprint (S : Finset V) (M : Finset (Finset V)) : ℕ :=
  min M.card (S.powersetCard 2\M).card

omit [Fintype V] in
theorem native_mixed_triangles_footprint (S : Finset V) (M : Finset (Finset V)) :
    (nativeMixedMaskTriangleRoster S M).card≤nativeMaskFootprint S M*S.card := by
  unfold nativeMaskFootprint
  by_cases h : M.card≤(S.powersetCard 2\M).card
  · rw [min_eq_left h]
    exact native_mixed_triangles_count_le S M
  · rw [min_eq_right (le_of_not_ge h)]
    exact native_mixed_triangles_count_le_hidden S M

omit [Fintype V] in
theorem native_mixed_mask_exponent_footprint (S : Finset V) (M : Finset (Finset V))
    (q : ℝ) (hq : 0≤q) (h1 : q≤1/2) :
    nativeMixedMaskExponent S M q≤
      24*(nativeMaskFootprint S M:ℝ)*(S.card:ℝ)^2*q^5+
      4*(nativeMaskFootprint S M:ℝ)*(S.card:ℝ)*q^4 := by
  have hd : (1:ℝ)/2≤1-q^3 := by
    have hh := pow_le_pow_left₀ hq h1 3
    norm_num at hh
    linarith
  let m := (nativeMaskFootprint S M:ℝ)
  let k := (S.card:ℝ)
  have hC : ((nativeMixedMaskTriangleRoster S M).card:ℝ)≤m*k := by
    unfold m k
    exact_mod_cast native_mixed_triangles_footprint S M
  have hPos : 0≤(6*k*q^5+q^4) := by unfold k; positivity
  unfold nativeMixedMaskExponent
  apply (div_le_iff₀ (show 0<1-q^3 from (by norm_num : (0:ℝ)<1/2).trans_le hd)).mpr
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ)≤2)) hPos
  have h' := mul_le_mul_of_nonneg_left hd (show 0≤24*m*k^2*q^5+4*m*k*q^4 by unfold m k; positivity)
  change 2*((nativeMixedMaskTriangleRoster S M).card:ℝ)*(6*k*q^5+q^4)≤
    (24*m*k^2*q^5+4*m*k*q^4)*(1-q^3)
  nlinarith only [h,h']

omit [Fintype V] in
theorem native_mixed_mask_log_polynomial (S : Finset V) (M : Finset (Finset V))
    (n : ℕ) (q C α β : ℝ) (hn : 0<n) (hq : 0≤q) (h1 : q≤1/2) (_hC : 0≤C)
    (hS : (S.card:ℝ)≤(n:ℝ)^α) (hM : (nativeMaskFootprint S M:ℝ)≤(n:ℝ)^β)
    (hQ : q≤C*(n:ℝ)^(-1/2:ℝ)) :
    nativeMixedMaskExponent S M q≤
      24*C^5*(n:ℝ)^(β+2*α-5/2)+4*C^4*(n:ℝ)^(β+α-2) := by
  let N := (n:ℝ)
  have hN : 0<N := by change (0:ℝ)<n; exact_mod_cast hn
  have hm : 0≤(nativeMaskFootprint S M:ℝ) := Nat.cast_nonneg _
  have hs : 0≤(S.card:ℝ) := Nat.cast_nonneg _
  have hq5 := pow_le_pow_left₀ hq hQ 5
  have hq4 := pow_le_pow_left₀ hq hQ 4
  have hSa := pow_le_pow_left₀ hs hS 2
  have h5 := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hM hSa (sq_nonneg _)
      (Real.rpow_nonneg hN.le _)) (by norm_num : (0:ℝ)≤24)) hq5 (pow_nonneg hq _)
      (by positivity : 0≤24*(N^β*(N^α)^2))
  have h4 := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hM hS hs (Real.rpow_nonneg hN.le _))
      (by norm_num : (0:ℝ)≤4)) hq4 (pow_nonneg hq _) (by positivity : 0≤4*(N^β*N^α))
  apply (native_mixed_mask_exponent_footprint S M q hq h1).trans
  have ht : 24*(nativeMaskFootprint S M:ℝ)*(S.card:ℝ)^2*q^5+
      4*(nativeMaskFootprint S M:ℝ)*(S.card:ℝ)*q^4≤
      24*N^β*(N^α)^2*(C*N^(-1/2:ℝ))^5+4*N^β*N^α*(C*N^(-1/2:ℝ))^4 := by
    simpa only [←mul_assoc] using add_le_add h5 h4
  apply ht.trans_eq
  change 24*N^β*(N^α)^2*(C*N^(-1/2:ℝ))^5+4*N^β*N^α*(C*N^(-1/2:ℝ))^4=_
  rw [mul_pow,mul_pow,←Real.rpow_mul_natCast hN.le,←Real.rpow_mul_natCast hN.le,←Real.rpow_mul_natCast hN.le]
  have h1' : N^β*N^(α*(2:ℕ))*N^((-1/2:ℝ)*(5:ℕ))=N^(β+2*α-5/2) := by
    rw [←Real.rpow_add hN,←Real.rpow_add hN]
    congr 1
    norm_num
    ring
  have h2' : N^β*N^α*N^((-1/2:ℝ)*(4:ℕ))=N^(β+α-2) := by
    rw [←Real.rpow_add hN,←Real.rpow_add hN]
    congr 1
    norm_num
    ring
  change 24*N^β*N^(α*(2:ℕ))*(C^5*N^((-1/2:ℝ)*(5:ℕ)))+
    4*N^β*N^α*(C^4*N^((-1/2:ℝ)*(4:ℕ)))=24*C^5*N^(β+2*α-5/2)+4*C^4*N^(β+α-2)
  rw [←h1',←h2']
  ring

theorem native_mask_tv_error_tendsto {ι : Type*} {F : Filter ι}
    (J : ι→ℝ) (h : Tendsto J F (𝓝 0)) :
    Tendsto (fun n=>√(Real.exp (J n)-1)/2) F (𝓝 0) := by
  have h₀ := (Real.continuous_exp.continuousAt.tendsto.comp h).sub_const (1:ℝ)
  simpa only [Function.comp_def,Real.exp_zero,sub_self,Real.sqrt_zero,zero_div] using h₀.sqrt.div_const (2:ℝ)

#print axioms native_mixed_mask_log_polynomial
#print axioms native_mask_tv_error_tendsto
end
end JSP960.CriticalQuery.FixedSample

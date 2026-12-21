module

public import BookPrivateCavityBFLOuterScale
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics

theorem outer_initial_relative_deficit {N v : ℕ} (hv : v+4≤N) :
    |(((N-4).descFactorial v:ℕ):ℝ)/(N:ℝ)^v-1|≤
      (v:ℝ)*((v+4:ℕ):ℝ)/(N:ℝ) := by
  have hNn : 0<N := by omega
  have hN : (0:ℝ)<N := by exact_mod_cast hNn
  have hB : (0:ℝ)<(N:ℝ)^v := pow_pos hN _
  have hl := (Nat.pow_le_pow_left (show N-4-v≤N-4+1-v by omega) v).trans
    (Nat.pow_sub_le_descFactorial (N-4) v)
  have hu := (Nat.descFactorial_le_pow (N-4) v).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hJ : (((N-4).descFactorial v:ℕ):ℝ)/(N:ℝ)^v≤1 :=
    (div_le_one₀ hB).mpr (by exact_mod_cast hu)
  have hLow : ((N:ℝ)-((v+4:ℕ):ℝ))^v≤((N-4).descFactorial v:ℝ) := by
    have H : (((N-4-v:ℕ):ℝ))^v≤((N-4).descFactorial v:ℝ) := by exact_mod_cast hl
    rw [Nat.cast_sub (show v≤N-4 by omega),Nat.cast_sub (show 4≤N by omega)] at H
    push_cast
    convert H using 2; ring
  let r := 1-((v+4:ℕ):ℝ)/(N:ℝ)
  have hv' : ((v+4:ℕ):ℝ)≤N := by exact_mod_cast hv
  have hL : r^v≤(((N-4).descFactorial v:ℕ):ℝ)/(N:ℝ)^v := by
    apply (le_div_iff₀ hB).mpr
    rw [← mul_pow,show r*(N:ℝ)=(N:ℝ)-((v+4:ℕ):ℝ) by unfold r; field_simp]
    exact hLow
  rw [abs_of_nonpos (sub_nonpos.mpr hJ)]
  have hB' := (outer_bernoulli (a:=((v+4:ℕ):ℝ)/(N:ℝ)) (by positivity)
    ((div_le_one hN).mpr hv') v).trans hL
  change _≤_
  rw [mul_div_assoc]
  linarith only [hB']


theorem eventually_outer_initial_deficit (v : ℕ) {η : ℝ} (hη : η<1) :
    ∀ᶠ N : ℕ in atTop,
    |((N-4).descFactorial v:ℝ) - (N:ℝ)^v| ≤ (N:ℝ)^v*(N:ℝ)^(-η) := by
  let C : ℝ := (v:ℝ)*((v+4:ℕ):ℝ)
  have H := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (sub_pos.mpr hη)).eventually_ge_atTop C)
  filter_upwards [H,eventually_ge_atTop (v+4)] with N hN hV
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hU : (0:ℝ)<(N:ℝ)^v := by positivity
  have h := outer_initial_relative_deficit hV
  change _≤C/(N:ℝ) at h
  have hh : C/(N:ℝ)≤(N:ℝ)^(-η) := by
    apply (div_le_iff₀ hN0).mpr
    nth_rw 2 [←Real.rpow_one (N:ℝ)]
    rw [←Real.rpow_add hN0,show -η+1=1-η by ring]
    exact hN
  have hR := mul_le_mul_of_nonneg_right (h.trans hh) hU.le
  have hEq : |((N-4).descFactorial v:ℝ)-(N:ℝ)^v| =
      |((N-4).descFactorial v:ℝ)/(N:ℝ)^v-1| * (N:ℝ)^v := by
    have hh : (((N-4).descFactorial v:ℝ)/(N:ℝ)^v-1)*(N:ℝ)^v =
        ((N-4).descFactorial v:ℝ)-(N:ℝ)^v := by field_simp [hU.ne']
    rw [← hh,abs_mul, abs_of_nonneg hU.le]
  rw [hEq,mul_comm ((N:ℝ)^v)]
  exact hR

end JSP960.BookPrivateCavity


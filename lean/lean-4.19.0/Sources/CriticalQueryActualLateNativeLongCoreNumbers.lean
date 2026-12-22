module

public import BookPrivateCavityBFLTriangleActual
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter
open scoped Topology
noncomputable section

theorem native_long_core_0795_numbers (c : ℝ) :
    ∀ᶠ R : ℝ in atTop,∀ (M : ℕ) (V nu : ℝ),0≤V→V≤R^2→
      R^(21/100:ℝ)≤(M:ℝ)→0≤nu→R^(-41/200:ℝ)/128≤1-nu→
      V*nu^(M+1)/(1-nu)≤R^(-c) := by
  filter_upwards [JSP960.BookPrivateCavity.eventually_two_exp_rpow_le_rpow
    (show 0<(1/200:ℝ) by norm_num) (c+4),eventually_ge_atTop (128:ℝ)] with R hExp hR
  intro M V ν hV hV2 hM hν hG
  have hR0 : 0<R := by linarith
  have hR1 : 1≤R := by linarith
  have hδ : 0<1-ν := (div_pos (Real.rpow_pos_of_pos hR0 _) (by norm_num)).trans_le hG
  have hNode : R^(-2:ℝ)≤1-ν := by
    have ha : R^(-1:ℝ)≤R^(-41/200:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    have hb : R^(-1:ℝ)≤(1:ℝ)/128 := by rw [Real.rpow_neg_one,←one_div]; exact one_div_le_one_div_of_le (by norm_num) hR
    have h := mul_le_mul ha hb (by positivity : 0≤R^(-1:ℝ))
      (by positivity : 0≤R^(-41/200:ℝ))
    rw [←Real.rpow_add hR0,show (-1:ℝ)+(-1)= -2 by norm_num] at h
    exact (h.trans_eq (by ring)).trans hG
  have hu : R^(1/200:ℝ)/128≤((M:ℝ)+1)*(1-ν) := by
    have ht : R^(21/100:ℝ)≤(M:ℝ)+1 := by linarith only [hM]
    calc
      _ = R^(21/100:ℝ)*(R^(-41/200:ℝ)/128) := by
        rw [←mul_div_assoc,←Real.rpow_add hR0]
        norm_num
      _ ≤ _ := mul_le_mul ht hG (by positivity) (by positivity)
  have h1 : ν≤Real.exp (-(1-ν)) := by linarith only [Real.add_one_le_exp (-(1-ν))]
  have h2 : ν^(M+1)≤Real.exp (-(R^(1/200:ℝ)/131072)) := by
    refine (pow_le_pow_left₀ hν h1 _).trans ?_
    rw [←Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have hp : 0≤R^(1/200:ℝ) := by positivity
    linarith only [hu,hp]
  have hVE : V/(1-ν)≤R^(4:ℝ) := by
    apply (div_le_iff₀ hδ).mpr
    have hh := mul_le_mul_of_nonneg_left hNode (show 0≤R^(4:ℝ) by positivity)
    rw [←Real.rpow_add hR0,show (4:ℝ)+(-2)=2 by norm_num] at hh
    exact hV2.trans ((show R^(2:ℕ)=R^(2:ℝ) by norm_num).le.trans hh)
  calc
    _ = (V/(1-ν))*ν^(M+1) := by ring
    _ ≤ R^(4:ℝ)*Real.exp (-(R^(1/200:ℝ)/131072)) := mul_le_mul hVE h2 (by positivity) (by positivity)
    _ ≤ R^(4:ℝ)*(2*Real.exp (-(R^(1/200:ℝ)/131072))) :=
      mul_le_mul_of_nonneg_left (by linarith only [Real.exp_nonneg (-(R^(1/200:ℝ)/131072))]) (by positivity)
    _ ≤ R^(4:ℝ)*R^(-(c+4)) := mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = _ := by rw [←Real.rpow_add hR0,show (4:ℝ)+ -(c+4)= -c by ring]

#print axioms native_long_core_0795_numbers
end
end JSP960.CriticalQuery.FixedSample


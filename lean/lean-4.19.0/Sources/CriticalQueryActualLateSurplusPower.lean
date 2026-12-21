module

public import CriticalQueryActualLateSevenTermPower
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

/-- Representative macro-scale paid terms for the marked calendar:
unavailable old-neighbor triples, the delayed read window, degree drift,
within-batch extra-mark collisions, and discarded near/shallow slots.
Small factors such as the child cap, codegree cap and fixed stencil
constants can be included in U. -/
def lateSurplusMacroBudget (R T W J U : ℝ) : ℝ :=
  U*(T^2*W/R^2 + T*W^3/R^2 + T*W/R^(3/2:ℝ) + T*W^2/R^2 + T/R + J*W/R)

theorem late_surplus_macro_power_upper
    (R T W J U a ε : ℝ) (hR : 1≤R) (hA : 2/3≤a) (hε : 0≤ε)
    (hT0 : 0≤T) (hW0 : 0≤W) (hJ0 : 0≤J) (hU0 : 0≤U)
    (hT : T≤R^a) (hW : W≤R^(a/2+ε)) (hJ : J≤R^(2*a-1+ε))
    (hU : U≤R^ε) :
    lateSurplusMacroBudget R T W J U≤6*R^(5*a/2-2+4*ε) := by
  have hr : 0<R := zero_lt_one.trans_le hR
  let q := 5*a/2-2+3*ε
  let z := R^q
  have prod (x y u v : ℝ) (hx : 0≤x) (hy : 0≤y) (h1 : x≤R^u) (h2 : y≤R^v) :
      x*y≤R^(u+v) := latePhysicalPowerMul R x y u v hr hx hy h1 h2
  have divR (x u v : ℝ) (hx : x≤R^u) (hv : u-v≤q) : x/R^v≤z := by
    apply (div_le_div_of_nonneg_right hx (Real.rpow_nonneg hr.le v)).trans
    rw [←Real.rpow_sub hr]
    exact Real.rpow_le_rpow_of_exponent_le hR hv
  have hT2 := latePhysicalPowerSquare R T a hr hT0 hT
  have hW2 := latePhysicalPowerSquare R W (a/2+ε) hr hW0 hW
  have hW3 : W^3≤R^(3*(a/2+ε)) := by
    rw [pow_succ,show 3*(a/2+ε)=2*(a/2+ε)+(a/2+ε) by ring]
    exact prod _ _ _ _ (sq_nonneg _) hW0 hW2 hW
  have h1 : T^2*W/R^2≤z := latePhysicalScaleDiv R _ _ q hR
    (prod _ _ _ _ (sq_nonneg _) hW0 hT2 hW) (by dsimp [q]; linarith)
  have h2 : T*W^3/R^2≤z := latePhysicalScaleDiv R _ _ q hR
    (prod _ _ _ _ hT0 (pow_nonneg hW0 _) hT hW3) (by dsimp [q]; linarith)
  have h3 : T*W/R^(3/2:ℝ)≤z := divR _ _ _ (prod _ _ _ _ hT0 hW0 hT hW)
    (by dsimp [q]; linarith)
  have h4 : T*W^2/R^2≤z := latePhysicalScaleDiv R _ _ q hR
    (prod _ _ _ _ hT0 (sq_nonneg _) hT hW2) (by dsimp [q]; linarith)
  have h5 : T/R≤z := by
    rw [←Real.rpow_one R]
    exact divR _ _ _ hT (by dsimp [q]; linarith)
  have h6 : J*W/R≤z := by
    rw [←Real.rpow_one R]
    exact divR _ _ _ (prod _ _ _ _ hJ0 hW0 hJ hW) (by dsimp [q]; linarith)
  have ht : U*z≤R^(ε+q) := prod U z ε q hU0 (Real.rpow_nonneg hr.le _) hU le_rfl
  unfold lateSurplusMacroBudget
  calc
    _≤U*(6*z) := mul_le_mul_of_nonneg_left (by linarith only [h1,h2,h3,h4,h5,h6]) hU0
    _=6*(U*z) := by ring
    _≤6*R^(ε+q) := mul_le_mul_of_nonneg_left ht (by norm_num)
    _=_ := by congr 2; dsimp [q]; ring

theorem late_surplus_power_has_margin (a : ℝ) (ha : a<4/5) :
    ∃ ε δ : ℝ,0<ε ∧ 0<δ ∧ 5*a/2-2+4*ε≤ -δ := by
  refine ⟨(4-5*a)/16,(4-5*a)/4,?_,?_,?_⟩ <;> linarith

#print axioms late_surplus_macro_power_upper
end
end JSP960.CriticalQuery.FixedSample


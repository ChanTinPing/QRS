module

public import CriticalQueryActualLateSevenTermBillBreakdown
@[expose] public section

/-! These are the powers in the late physical debt, not asymptotic
assumptions about the true random host. The dominant exponent is
5a-4; all deterministic normalization losses are explicit. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

theorem latePhysicalPowerMul (R x y a b : ℝ) (hR : 0<R) (_hx : 0≤x) (hy : 0≤y)
    (hA : x≤R^a) (hB : y≤R^b) : x*y≤R^(a+b) := by
  rw [Real.rpow_add hR]
  exact mul_le_mul hA hB hy (Real.rpow_nonneg hR.le _)

theorem latePhysicalPowerSquare (R x a : ℝ) (hR : 0<R) (hx : 0≤x)
    (hA : x≤R^a) : x^2≤R^(2*a) := by
  rw [pow_two,show 2*a=a+a by ring]
  exact latePhysicalPowerMul R x x a a hR hx hx hA hA

theorem latePhysicalScaleDiv (R x a q : ℝ) (hR : 1≤R)
    (hA : x≤R^a) (hQ : a-2≤q) : x/R^2≤R^q := by
  have hr : 0<R := zero_lt_one.trans_le hR
  have H := div_le_div_of_nonneg_right hA (sq_nonneg R)
  have h := Real.rpow_le_rpow_of_exponent_le hR hQ
  rw [Real.rpow_sub hr,Real.rpow_two] at h
  exact H.trans h

theorem actual_late_seven_term_scaled_power
    (R K B p D n J A F C L U O ε a δ : ℝ) (hR : 1≤R) (ha : 3/4≤a) (hε : 0≤ε)
    (hK0 : 0≤K) (hB0 : 0≤B) (hp0 : 0≤p) (hJ0 : 0≤J) (hA0 : 0≤A)
    (hF0 : 0≤F) (hC0 : 0≤C) (hL0 : 0≤L) (hU0 : 0≤U)
    (hK : K≤R^a) (hB : B≤R^ε) (hp : p≤R^(-1+ε)) (hA : A≤R^ε)
    (hF : F≤R^(a+1+ε)) (hC : C≤R^(a-1+ε)) (hL : L≤R^(a-1+ε))
    (hJ : J≤R^(2*a-1+ε)) (hU : U≤R^(2*a-1+ε)) (hO : O≤R^(2-δ))
    (hX : |p*D-D^2/n|≤R^(-1+ε)) :
    (F+O+3*K^2*L+K*latePhysicalSquareCommon p D n K B J A F C U)/R^2≤
      22*R^(5*a-4+4*ε)+R^(-δ) := by
  have hr : 0<R := zero_lt_one.trans_le hR
  have hK2 := latePhysicalPowerSquare R K a hr hK0 hK
  have hA2 := latePhysicalPowerSquare R A ε hr hA0 hA
  have hp2 := latePhysicalPowerSquare R p (-1+ε) hr hp0 hp
  have hU2 := latePhysicalPowerSquare R U (2*a-1+ε) hr hU0 hU
  have hJ2 := latePhysicalPowerSquare R J (2*a-1+ε) hr hJ0 hJ
  have hX2 := latePhysicalPowerSquare R |p*D-D^2/n| (-1+ε) hr (abs_nonneg _) hX
  rw [sq_abs] at hX2
  have hKB := latePhysicalPowerMul R (K^2) B (2*a) ε hr (sq_nonneg _) hB0 hK2 hB
  have hKB2 := latePhysicalPowerSquare R (K^2*B) (2*a+ε) hr (by positivity) hKB
  let q := 5*a-4+4*ε
  let Z := R^q
  have Z0 : 0≤Z := Real.rpow_nonneg hr.le _
  have hpM (x y a b : ℝ) (hx : 0≤x) (hy : 0≤y)
      (hA : x≤R^a) (hB : y≤R^b) : x*y≤R^(a+b) :=
    latePhysicalPowerMul R x y a b hr hx hy hA hB
  have hDiv (x a : ℝ) (hx : x≤R^a) (ha : a-2≤q) : x/R^2≤Z := latePhysicalScaleDiv R x a q hR hx ha
  have h1 := hDiv F (a+1+ε) hF (by dsimp [q]; linarith)
  have h2 := latePhysicalScaleDiv R O (2-δ) (-δ) hR hO (by linarith)
  have h3 := hDiv (K^2*L) _ (hpM _ _ _ _ (sq_nonneg _) hL0 hK2 hL)
    (by dsimp [q]; linarith)
  have h4 := hDiv (K*p^2) _ (hpM _ _ _ _ hK0 (sq_nonneg _) hK hp2) (by dsimp [q]; linarith)
  have h5 := hDiv (K*U^2) _ (hpM _ _ _ _ hK0 (sq_nonneg _) hK hU2) (by dsimp [q]; linarith)
  have h6 := hDiv (K^2*A^2*C) _ (hpM _ _ _ _ (by positivity) hC0
    (hpM _ _ _ _ (sq_nonneg _) (sq_nonneg _) hK2 hA2) hC) (by dsimp [q]; linarith)
  have h7 := hDiv (K*J^2) _ (hpM _ _ _ _ hK0 (sq_nonneg _) hK hJ2) (by dsimp [q]; linarith)
  have h8 := hDiv (K*(K^2*(p*D-D^2/n)^2)) _ (hpM _ _ _ _ hK0 (by positivity) hK
      (hpM _ _ _ _ (sq_nonneg _) (sq_nonneg _) hK2 hX2)) (by dsimp [q]; linarith)
  have h9 := hDiv (K*p^2*(K^2*B)^2) _ (hpM _ _ _ _ (by positivity) (sq_nonneg _)
    (hpM _ _ _ _ hK0 (sq_nonneg _) hK hp2) hKB2) (by dsimp [q]; linarith)
  have h10 := hDiv (K*p^2*J^2) _ (hpM _ _ _ _ (by positivity) (sq_nonneg _)
    (hpM _ _ _ _ hK0 (sq_nonneg _) hK hp2) hJ2) (by dsimp [q]; linarith)
  have h11 := hDiv (K*p^2*(K*F)) _ (hpM _ _ _ _ (by positivity) (by positivity)
    (hpM _ _ _ _ hK0 (sq_nonneg _) hK hp2)
    (hpM _ _ _ _ hK0 hF0 hK hF)) (by dsimp [q]; linarith)
  have hRewrite :
      (F+O+3*K^2*L+K*latePhysicalSquareCommon p D n K B J A F C U)/R^2 =
        F/R^2+O/R^2+3*(K^2*L/R^2)+(K*p^2)/R^2+
          3*(K*U^2/R^2)+3*(K^2*A^2*C/R^2)+(K*J^2)/R^2+
          (K*(K^2*(p*D-D^2/n)^2))/R^2+
          (3/4)*(K*p^2*(K^2*B)^2/R^2)+3*(K*p^2*J^2/R^2)+3*(K*p^2*(K*F)/R^2) := by
    unfold latePhysicalSquareCommon
    ring
  rw [hRewrite]
  change _≤22*Z+R^(-δ)
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,Z0]

theorem actual_late_seven_term_positive_margin (a : ℝ) (ha : a<4/5) :
    ∃ ε δ : ℝ,0<ε ∧ 0<δ ∧ 5*a-4+4*ε≤ -δ := by
  refine ⟨(4-5*a)/16,(4-5*a)/4,?_,?_,?_⟩ <;> linarith

#print axioms actual_late_seven_term_scaled_power
end
end JSP960.CriticalQuery.FixedSample

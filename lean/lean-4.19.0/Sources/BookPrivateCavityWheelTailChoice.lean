module

public import BookPrivateCavityWheelThinBudget
@[expose] public section

namespace JSP960.BookPrivateCavity
open scoped BigOperators

noncomputable def wheelQuadraticConstant (r : ℕ) : ℝ :=
  12*((2*(r+3):ℕ):ℝ)*normalizedWheelJump r

noncomputable def wheelLinearConstant (r : ℕ) (M d δ : ℝ) : ℝ :=
  let b : ℝ := (2*(r+3):ℕ)
  4*(3*b^2/M + 4*b*δ + 2*b^2/d)

theorem wheelGlobalRate_eq (r : ℕ) (τ M d δ : ℝ) :
    wheelGlobalRate r τ M d δ =
      τ*wheelLinearConstant r M d δ + wheelQuadraticConstant r*τ^2/d := by
  unfold wheelGlobalRate wheelLinearConstant wheelQuadraticConstant
  ring

theorem wheel_choose_tilt (r : ℕ) {M d δ η L ℓ : ℝ}
    (hM : 0 < M) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hL : 1 ≤ L) (hℓ : ℓ ≤ L)
    (hBias : wheelLinearConstant r M d δ * L ≤ η/4) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ*normalizedWheelJump r ≤ d ∧
      -τ*η + wheelGlobalRate r τ M d δ * ℓ ≤
        -(d*η^2/(8*wheelQuadraticConstant r*L)) := by
  let A := wheelQuadraticConstant r
  let J := normalizedWheelJump r
  have hJ : 0 < J := by unfold J normalizedWheelJump; positivity
  have hAJ : J ≤ A := by
    dsimp [A,wheelQuadraticConstant,J]
    apply le_mul_of_one_le_left hJ.le
    have hb : (1:ℝ) ≤ ((2*(r+3):ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*(r+3) by omega)
    linarith
  have hA : 0 < A := hJ.trans_le hAJ
  have hL0 : 0 < L := by linarith
  let τ := d*η/(4*A*L)
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have hJump : τ*J ≤ d := by
    dsimp [τ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < 4*A*L by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_right (show d*η ≤ d by nlinarith [mul_le_mul_of_nonneg_left hη1 hd.le]) hJ.le
    have ha := mul_le_mul_of_nonneg_left hAJ hd.le
    have hl := mul_le_mul_of_nonneg_left hL (show 0 ≤ d*A by positivity)
    linarith only [hh,ha,hl,show 0 ≤ d*A*L by positivity]
  refine ⟨τ,hτ,hJump,?_⟩
  have hR : 0 ≤ wheelGlobalRate r τ M d δ := by unfold wheelGlobalRate normalizedWheelJump; positivity
  have hR' : wheelGlobalRate r τ M d δ * ℓ ≤
      τ*(wheelLinearConstant r M d δ * L) + A*τ^2/d*L := by
    calc
      _ ≤ wheelGlobalRate r τ M d δ * L := mul_le_mul_of_nonneg_left hℓ hR
      _ = _ := by rw [wheelGlobalRate_eq]; dsimp [A]; ring
  have hb := mul_le_mul_of_nonneg_left hBias hτ
  have hv : (A*τ^2/d)*L = τ*(η/4) := by
    dsimp [τ]
    field_simp [hA.ne',hL0.ne',hd.ne']

  have hE : τ*η/2 = d*η^2/(8*A*L) := by
    dsimp [τ]
    field_simp [hA.ne',hL0.ne']
    ring
  change -τ*η + wheelGlobalRate r τ M d δ * ℓ ≤ -(d*η^2/(8*A*L))
  rw [← hE]
  rw [hv] at hR'
  linarith only [hR',hb]

theorem wheel_tilt_polynomial_tail (r : ℕ) {M d δ η L ℓ N q : ℝ}
    (hM : 0 < M) (hd : 0 < d) (hδ : 0 ≤ δ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hL : 1 ≤ L) (hℓ : ℓ ≤ L)
    (hBias : wheelLinearConstant r M d δ * L ≤ η/4)
    (hN : 0 < N) (hTail : 8*wheelQuadraticConstant r*L*(q*Real.log N) ≤ d*η^2) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ*normalizedWheelJump r ≤ d ∧
      Real.exp (-τ*η + wheelGlobalRate r τ M d δ * ℓ) ≤ N^(-q) := by
  obtain ⟨τ,hτ,hJ,hE⟩ := wheel_choose_tilt r hM hd hδ hη0 hη1 hL hℓ hBias
  refine ⟨τ,hτ,hJ,?_⟩
  rw [Real.rpow_def_of_pos hN]
  apply Real.exp_le_exp.mpr
  refine hE.trans ?_
  have hA : 0 < wheelQuadraticConstant r := by
    unfold wheelQuadraticConstant normalizedWheelJump
    positivity
  have hL0 : 0 < L := by linarith
  have h : q*Real.log N ≤ d*η^2/(8*wheelQuadraticConstant r*L) :=
    (le_div_iff₀ (show 0 < 8*wheelQuadraticConstant r*L by positivity)).mpr (by
      rw [mul_comm (q*Real.log N)]
      exact hTail)
  linarith only [h]

end JSP960.BookPrivateCavity


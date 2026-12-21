module

public import ZigzagDenseTagDeficit
@[expose] public section

/-! Uniform first-order control for the actual retained intensity. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

set_option maxHeartbeats 650000 in
theorem retained_intensity_window {u b : ℕ → ℕ} {a p : ℝ} (h : Peak u b a) {zmax ηmax : ℕ → ℝ}
    (hz : OrderAt u zmax p) (hη : OrderAt u ηmax (-1)) (phase : a+p < 6/5)
    {C : ℝ} (Cpos : 0 < C) {ε : ℝ} (eps : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (R : ER.Edges (u i)), R ⊆ ER.pairs (u i) → (R.card:ℝ) ≤ C*(u i)*(b i) →
      ∀ D : ℕ, (D:ℝ) ≤ C*(b i) → (∀ v, forcedDegree R v ≤ D) →
      ∀ (θ : EdgeField (u i)) (z : Label (u i) (b i) → ℝ),
        (∀ e ∈ ER.pairs (u i), |θ e| ≤ ηmax i) → (∀ s, 0 ≤ z s ∧ z s ≤ zmax i) →
        |(∑ s ∈ univ.filter (retained R), taggedMarginal R θ z s) -
          (fairIntensity z-(∑ e ∈ ER.pairs (u i), θ e*fairEdgeIntensity z e)/2+
            ∑ e ∈ R, fairEdgeIntensity z e)| ≤ ε := by
  let w := OrderAt.base h.large
  let M := h.amount.mul hz
  let c (x : ℝ) (hx : 0 < x) := OrderAt.fixed h.large hx
  have ηsmall := ((c 3 (by norm_num)).mul (hη.mul (h.small.nat 2))).smaller (c 1 zero_lt_one) h.large (by norm_num)
  have B₁ := ((c 22 (by norm_num)).mul (((hη.nat 2).mul (h.small.nat 4)).mul M)).zero h.large (by norm_num; linarith)
  have B₂ := ((c (2*C) (by positivity)).mul (((hη.mul M).mul (h.small.nat 5)).div w)).zero h.large (by norm_num; linarith)
  have B₃ := ((c (9*C^2) (by positivity)).mul ((M.mul (h.small.nat 8)).div (w.nat 2))).zero h.large (by norm_num; linarith)
  have e3 : 0 < ε/3 := by positivity
  filter_upwards [h.big.eventually (eventually_ge_atTop (4:ℝ)), h.lt,hz.pos,hη.pos,ηsmall,
    B₁.eventually (gt_mem_nhds e3),B₂.eventually (gt_mem_nhds e3),B₃.eventually (gt_mem_nhds e3)] with
    i b4 bu zz hh hs A₁ A₂ A₃ R legal Rsize D Dsize degree θ z field nn
  let x := (u i:ℝ)
  let y := (b i:ℝ)
  let Q := ((b i).choose 2:ℝ)
  let H := ηmax i
  let F := expected (u i) (b i)*zmax i
  have x0 : 0 < x := by unfold x; exact_mod_cast (show 0 < u i by omega)
  have y0 : 0 ≤ y := by unfold y; positivity
  have y1 : 1 ≤ y := by unfold y; linarith
  have Qn : 0 ≤ Q := by unfold Q; positivity
  have hH : 0 ≤ H := hh.le
  have hF : 0 ≤ F := by unfold F expected; positivity
  have hb : 4 ≤ b i := by exact_mod_cast b4
  have Qy : Q ≤ y^2 := by
    unfold Q y
    rw [Nat.cast_choose_two]
    nlinarith only [sq_nonneg y,y0]
  have sm : 3*H*Q ≤ 1 := (mul_le_mul_of_nonneg_left Qy (by positivity)).trans (by simpa only [mul_assoc] using hs.le)
  have main := retained_intensity_error R θ z (fun t => (nn t).1) hH sm field
  have F₁ := fairIntensity_le z (fun t => (nn t).2) bu.le zz.le
  have F₂ := fairForcedIntensity_le R legal z (fun t => (nn t).2) (by omega) bu.le zz.le
  have F₃ := denseTagDeficit_le R legal z nn zz.le hb bu.le D degree
  have S₁ : 22*(H*Q)^2*fairIntensity z ≤ ε/3 := by
    have nn' : 0 ≤ H*Q := mul_nonneg hH Qn
    have e := (mul_le_mul_of_nonneg_left F₁ (by positivity)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn' (mul_le_mul_of_nonneg_left Qy hH) 2)
        (show (0:ℝ) ≤ 22 by norm_num)) hF)
    refine e.trans ((le_of_eq ?_).trans A₁.le)
    change 22*(H*y^2)^2*F = 22*((H^2*y^4)*F)
    ring
  have S₂ : H*(Q+1)*(∑ e ∈ R, fairEdgeIntensity z e) ≤ ε/3 := by
    have e : Q+1 ≤ 2*y^2 := by nlinarith only [Qy,mul_nonneg (sub_nonneg.mpr y1) (show 0≤y+1 by positivity)]
    refine (mul_le_mul_of_nonneg_left F₂ (by positivity)).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left e hH)
      (mul_le_mul_of_nonneg_right Rsize (show 0 ≤ F*(y/x)^2 by positivity)) (by positivity) (by positivity)).trans ?_
    refine (le_of_eq ?_).trans A₂.le
    change H*(2*y^2)*(C*x*y*(F*(y/x)^2)) = (2*C)*(H*F*y^5/x)
    field_simp [x0.ne']
  have S₃ : (Q+2)*(∑ s ∈ univ.filter (fun s => ¬ retained R s), fairTagged z s) ≤ ε/3 := by
    have e : Q+2 ≤ 3*y^2 := by nlinarith only [Qy,mul_nonneg (sub_nonneg.mpr y1) (show 0≤y+1 by positivity)]
    refine (mul_le_mul_of_nonneg_left F₃ (by positivity)).trans ?_
    have r0 : 0 ≤ (R.card:ℝ) := by positivity
    have r' : (R.card:ℝ)*(2*D)*(y/x)^3 ≤ (C*x*y)*(2*(C*y))*(y/x)^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul Rsize (mul_le_mul_of_nonneg_left Dsize (by norm_num))
        (by positivity) (by positivity)) (by positivity)
    have r'' : (R.card:ℝ)^2*(y/x)^4 ≤ (C*x*y)^2*(y/x)^4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0 Rsize _) (by positivity)
    refine (mul_le_mul e (mul_le_mul_of_nonneg_left (add_le_add r' r'') hF) (by positivity) (by positivity)).trans ?_
    have y7 : y^7 ≤ y^8 := pow_le_pow_right₀ y1 (by norm_num)
    calc
      _ = (6*C^2)*(F*y^7/x^2)+(3*C^2)*(F*y^8/x^2) := by field_simp [x0.ne']; ring
      _ ≤ (6*C^2)*(F*y^8/x^2)+(3*C^2)*(F*y^8/x^2) := by
        exact add_le_add_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left y7 hF) (sq_nonneg x))
          (mul_nonneg (show (0:ℝ) ≤ 6 by norm_num) (sq_nonneg C))) _
      _ = 9*C^2*(F*y^8/x^2) := by ring
      _ ≤ ε/3 := A₃.le
  exact main.trans (by linarith only [S₁,S₂,S₃])

end Response.Zigzag.Replica.FibreRepair

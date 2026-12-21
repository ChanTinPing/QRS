module

public import Response.SATSign.FaceHighTilt
@[expose] public section

namespace Response.SATSign
open Filter Finset Topology

noncomputable def highBluePsi (θ : ℝ) : ℝ := if θ=0 then 1 else (1-Real.exp (-θ))/θ

private noncomputable def highBlueClock (θ u : ℝ) : ℝ :=
  if θ=0 then u else (Real.exp (-θ*(1-u))-Real.exp (-θ))/θ

private theorem highBlueClock_zero (θ : ℝ) : highBlueClock θ 0=0 := by
  by_cases h : θ=0 <;> simp [highBlueClock,h]

private theorem highBlueClock_one (θ : ℝ) : highBlueClock θ 1=highBluePsi θ := by
  by_cases h : θ=0 <;> simp [highBlueClock,highBluePsi,h]

private theorem highExp_gap (x : ℝ) : Real.exp x-1≤x*Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  nlinarith only [h]

/-- Exact elementary clock increment bound. No differentiation of the
probability transport or the query is used. -/
theorem highBlue_clock_step {θ u h : ℝ} (hθ : 0≤θ) (_hh : 0≤h) :
    highBlueClock θ (u+h)-highBlueClock θ u≤h*Real.exp (θ*h)*Real.exp (-θ*(1-u)) := by
  by_cases he : θ=0
  · simp [highBlueClock,he]
  have hpos : 0<θ := lt_of_le_of_ne hθ (Ne.symm he)
  simp only [highBlueClock]
  simp only [ite_false,he]
  have expEq : Real.exp (-θ*(1-(u+h)))=Real.exp (-θ*(1-u))*Real.exp (θ*h) := by rw [← Real.exp_add]; congr 1; ring
  rw [expEq,← sub_div]
  have H := mul_le_mul_of_nonneg_left (highExp_gap (θ*h)) (Real.exp_nonneg (-θ*(1-u)))
  apply (div_le_iff₀ hpos).2
  nlinarith only [H]

/-- Combine the first-order one-mark Poisson strip price with the exact
exponential inverse survival tariff. The resulting charge is against
a fixed scalar clock that telescopes over equal strips. -/
theorem highBlue_strip {θ ρ D u h Δ : ℝ} (hθ : 0≤θ) (hρ : 0≤ρ) (hD : 0≤D) (hh : 0≤h)
    (hΔ : h*ρ*Real.exp (-h*ρ)*Real.exp (-θ*(1-u))*D≤Δ) :
    ρ*D*Real.exp (-(ρ+θ)*h)*(highBlueClock θ (u+h)-highBlueClock θ u)≤Δ := by
  have hC := mul_le_mul_of_nonneg_left (highBlue_clock_step (u:=u) hθ hh)
    (show 0≤ρ*D*Real.exp (-(ρ+θ)*h) from mul_nonneg (mul_nonneg hρ hD) (Real.exp_nonneg _))
  have hE : (ρ*D*Real.exp (-(ρ+θ)*h))*(h*Real.exp (θ*h)*Real.exp (-θ*(1-u))) =
      h*ρ*Real.exp (-h*ρ)*Real.exp (-θ*(1-u))*D := by
    have he : Real.exp (-(ρ+θ)*h)*Real.exp (θ*h)=Real.exp (-h*ρ) := by rw [← Real.exp_add]; congr 1; ring
    calc
      _ = h*ρ*(Real.exp (-(ρ+θ)*h)*Real.exp (θ*h))*Real.exp (-θ*(1-u))*D := by ring
      _ = _ := by rw [he]
  rw [hE] at hC
  exact hC.trans hΔ

/-- Integrate the single-mark lower bound by exact telescoping and a
scalar exponential limit. This replaces differentiating an infinite
Poisson series with a sequence of genuine finite comparisons. -/
theorem highBlue_telescoping (F : ℝ→ℝ) {θ ρ D : ℝ} (hθ : 0≤θ) (hρ : 0≤ρ) (hD : 0≤D)
    (hsmall : ∀ u h,0≤u→0≤h→u+h≤1→
      h*ρ*Real.exp (-h*ρ)*Real.exp (-θ*(1-u))*D≤F (u+h)-F u) :
    ρ*D*highBluePsi θ≤F 1-F 0 := by
  have hN (N : ℕ) (hN : 0<N) : ρ*D*Real.exp (-(ρ+θ)/(N:ℝ))*highBluePsi θ≤F 1-F 0 := by
    have hNr : 0<(N:ℝ) := by exact_mod_cast hN
    let A := ρ*D*Real.exp (-(ρ+θ)/(N:ℝ))
    let G := fun u=>F u-A*highBlueClock θ u
    have hS (j : ℕ) (hJ : j<N) : G ((j:ℝ)/N)≤G (((j+1:ℕ):ℝ)/N) := by
      have h₀ : 0≤(j:ℝ)/(N:ℝ) := by positivity
      have h₁ : 0≤1/(N:ℝ) := by positivity
      have he : (j:ℝ)/(N:ℝ)+1/(N:ℝ)=((j+1:ℕ):ℝ)/(N:ℝ) := by
        push_cast
        ring
      have h₂ : (j:ℝ)/(N:ℝ)+1/(N:ℝ)≤1 := by
        rw [he]
        exact (div_le_one hNr).2 (by exact_mod_cast hJ)
      have hh := highBlue_strip hθ hρ hD h₁ (hsmall _ _ h₀ h₁ h₂)
      rw [he,show -(ρ+θ)*(1/(N:ℝ))=-(ρ+θ)/(N:ℝ) by ring] at hh
      dsimp [G,A]
      linarith only [hh]
    have hInd (j : ℕ) (hj : j≤N) : G 0≤G ((j:ℝ)/N) := by
      induction j with
      | zero => simp
      | succ j ih => exact (ih (Nat.le_of_succ_le hj)).trans (hS j hj)
    have h := hInd N le_rfl
    rw [div_self hNr.ne'] at h
    dsimp [G] at h
    rw [highBlueClock_zero,highBlueClock_one,mul_zero,sub_zero] at h
    linarith only [h]
  have hlim : Tendsto (fun N : ℕ=> -(ρ+θ)/((N+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ=>((N+1:ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop h
  have hExp := (Real.continuous_exp.tendsto 0).comp hlim
  simp only [Real.exp_zero] at hExp
  have hA : Tendsto (fun _ : ℕ=>ρ*D) atTop (𝓝 (ρ*D)) := tendsto_const_nhds
  have hL := ((hA.mul hExp).mul
    (tendsto_const_nhds : Tendsto (fun _ : ℕ=>highBluePsi θ) atTop (𝓝 (highBluePsi θ))))
  have ha := le_of_tendsto hL (Filter.Eventually.of_forall fun N=>hN (N+1) (Nat.zero_lt_succ _))
  simpa only [mul_one] using ha

end Response.SATSign

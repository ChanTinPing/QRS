module

public import TrueFourCycleEffectiveSignedResourceProxyTetraSharpPhase
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- Price a single effective six-life tetrahedron from its exact bare
and conditional winning-face masses (which may be heterogeneous).
Only the *difference* from the bare mass enters the linear error. -/
theorem effective_proxy_tetra_half_brace_sharp_phase
    {D u v a b c l₀ l₁ l₂ x₀ x₁ x₂ p₁ p₂ q₀ q₁ q₂ : ℝ}
    (hD : 0<D) (hu : 0≤u) (hv : 0≤v) (hvu : v≤u)
    (ha : 0≤a ∧ a≤2*Real.exp (-u)) (hb : 0≤b ∧ b≤2*Real.exp (-v))
    (hc : 0≤c ∧ c≤2*Real.exp (-v))
    (hL₀ : l₀≤4*u/D) (hL₁ : l₁≤4*v/D) (hL₂ : l₂≤4*v/D)
    (hx₀ : 0≤x₀ ∧ x₀≤l₀ ∧ |x₀-l₀|≤16*Real.exp u/D^2)
    (hx₁ : 0≤x₁ ∧ x₁≤l₁ ∧ |x₁-l₁|≤16*Real.exp v/D^2)
    (hx₂ : 0≤x₂ ∧ x₂≤l₂ ∧ |x₂-l₂|≤16*Real.exp v/D^2)
    (hp₁ : 0≤p₁ ∧ p₁≤l₁ ∧ |p₁-l₁|≤16*Real.exp v/D^2)
    (hp₂ : 0≤p₂ ∧ p₂≤l₂ ∧ |p₂-l₂|≤16*Real.exp v/D^2)
    (hq₀ : |q₀-l₀|≤16*Real.exp u/D^2)
    (hq₁ : |q₁-l₁|≤16*Real.exp u/D^2)
    (hq₂ : |q₂-l₂|≤16*Real.exp u/D^2) :
    |a*b*c*(-(q₀+q₁+q₂)+x₀+(p₁+p₂)-x₀*(p₁+p₂))|≤
      (1792/D^2)*Real.exp (-u)*(Real.exp (-v))^2*Real.exp u ∧
    |b*c*(-(p₁+p₂)+x₁+x₂-x₁*x₂)|≤(512/D^2)*Real.exp (-v) := by
  have hvu₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvu (show (0:ℝ)≤4 by norm_num)) hD.le
  have hvu₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hvu) (show (0:ℝ)≤16 by norm_num)) (by positivity : 0≤D^2)
  have h12 : p₁+p₂≤8*u/D :=
    (add_le_add (hp₁.2.1.trans (hL₁.trans hvu₁)) (hp₂.2.1.trans (hL₂.trans hvu₁))).trans_eq (by ring)
  have hDiff₀ : |x₀-q₀|≤32*Real.exp u/D^2 := by
    rw [show x₀-q₀=(x₀-l₀)-(q₀-l₀) by ring]
    exact (abs_sub _ _).trans ((add_le_add hx₀.2.2 hq₀).trans_eq (by ring))
  have hDiff₁ : |p₁-q₁|≤32*Real.exp u/D^2 := by
    rw [show p₁-q₁=(p₁-l₁)-(q₁-l₁) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hp₁.2.2.trans hvu₂) hq₁).trans_eq (by ring))
  have hDiff₂ : |p₂-q₂|≤32*Real.exp u/D^2 := by
    rw [show p₂-q₂=(p₂-l₂)-(q₂-l₂) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hp₂.2.2.trans hvu₂) hq₂).trans_eq (by ring))
  have hLin : |-(q₀+q₁+q₂)+x₀+(p₁+p₂)|≤96*Real.exp u/D^2 := by
    rw [show -(q₀+q₁+q₂)+x₀+(p₁+p₂)=(x₀-q₀)+(p₁-q₁)+(p₂-q₂) by ring]
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hDiff₀ hDiff₁))
      hDiff₂).trans_eq (by ring))
  have hNeu : |-(p₁+p₂)+x₁+x₂|≤64*Real.exp v/D^2 := by
    rw [show -(p₁+p₂)+x₁+x₂=((x₁-l₁)-(p₁-l₁))+((x₂-l₂)-(p₂-l₂)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hx₁.2.2 hp₁.2.2))
      ((abs_sub _ _).trans (add_le_add hx₂.2.2 hp₂.2.2))).trans_eq (by ring))
  exact effective_proxy_tetra_contrast_sharp_phase hD hu hv ha hb hc
    ⟨hx₀.1,hx₀.2.1.trans hL₀⟩ ⟨add_nonneg hp₁.1 hp₂.1,h12⟩
    ⟨hx₁.1,hx₁.2.1.trans hL₁,hx₂.1,hx₂.2.1.trans hL₂⟩ hLin hNeu

#print axioms effective_proxy_tetra_half_brace_sharp_phase
end
end JSP960.TrueFourCycle


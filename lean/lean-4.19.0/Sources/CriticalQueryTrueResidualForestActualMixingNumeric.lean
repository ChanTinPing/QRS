module

public import CriticalQueryTrueResidualForestActualBranchTailPower
public import CriticalQueryTrueResidualForestActualBranchSmallWidth
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Filter Finset JSP960.BookJointSurvival.Timeline FixedSample
open scoped Topology
noncomputable section

/-- Choose fixed branch/chord horizons and then a power width small
enough simultaneously with both horizons. -/
theorem forest_common_hole_mixing_numeric (α : ℝ) (hα : 0<α) (L W : ℕ) (hL' : 6<α*(L:ℝ)) :
    ∃ wExp > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let r := √(n:ℝ)
      let w := 2*⌈(n:ℝ)^wExp⌉₊+5
      ∀ (N D ω σ : ℝ), 0≤N → N≤r^2 → r/32≤D → 
        0≤ω → ω≤r^(-α) → 0≤σ → σ≤r^(-α) → 
        let Z := (w:ℝ)*σ
        let η := Z+Real.exp Z*Z^2
        let F := ∑ i∈range (L+1),(2:ℝ)^i*(w:ℝ)^i
        let T := η+(w:ℝ)*(8*F*η)
        (w:ℝ)^W≤r^(1/20:ℝ) ∧ (w:ℝ)≤r^(1/100:ℝ) ∧
        4352*ω≤1 ∧ 2*N*(4352*ω)^L≤1/r ∧
        Z≤1/4 ∧ T≤1/64 ∧ 40*T^2≤η ∧ (w:ℝ)*ω≤1/16 ∧
        Real.sqrt (4*N/D-1)*Real.sqrt ((ω^2)^L*((w:ℝ)^(L+1))^2)≤1/2 := by
  let C := 1+8*((L:ℝ)+1)*(2:ℝ)^L
  let J := max W (2*L+3)
  let θ := min (1/100:ℝ) (α/4)
  have hθ : 0<θ := lt_min (by norm_num) (by positivity)
  obtain ⟨wExp,hWe,hWidth⟩ := forest_width_all_polynomials J (θ/2) (by positivity)
  have hTiny := eventual_const_rpow_absorption (c:=128*C^2) (a:=(θ-α)/2) (b:=0)
    (by have h : θ≤α/4 := min_le_right _ _; linarith only [h,hα])
  have hMin := eventual_const_rpow_absorption (c:=16) (a:=(θ-α)/2) (b:=0)
    (by have h : θ≤α/4 := min_le_right _ _; linarith only [h,hα])
  have hε := eventual_const_rpow_absorption (c:=2*(4352:ℝ)^L)
    (a:=(3-α*(L:ℝ))/2) (b:=0) (by linarith only [hL'])
  have hω' := eventual_const_rpow_absorption (c:=4352) (a:=-α/2) (b:=0) (by linarith only [hα])
  refine ⟨wExp,hWe,?_⟩
  filter_upwards [hWidth,hTiny,hMin,hε,hω',eventually_ge_atTop (64:ℕ)] with n hWidth hTiny hMin hε hω' hn
  dsimp only
  intro N D ω σ hN hNR hD hω hωU hσ hσU
  let r := √(n:ℝ)
  let w := 2*⌈(n:ℝ)^wExp⌉₊+5
  have hw1 : 1≤w := by unfold w; omega
  have hw1' : 1≤(w:ℝ) := by exact_mod_cast hw1
  have hr8 : 8≤r := by
    have h := Real.sqrt_le_sqrt (show (64:ℝ)≤n by exact_mod_cast hn)
    simpa only [r,show √(64:ℝ)=8 by rw [show (64:ℝ)=8^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤8)]] using h
  have hr1 : 1≤r := by linarith only [hr8]
  have hr0 : 0<r := zero_lt_one.trans_le hr1
  have hW : (w:ℝ)^J≤r^θ := by
    unfold r
    rw [native_sqrt_power_to_population]
    push_cast [w]
    convert hWidth using 2; ring
  have hK (k : ℕ) (hk : k≤J) : (w:ℝ)^k≤r^θ := (pow_le_pow_right₀ hw1' hk).trans hW
  have hJ0 : 2*L+3≤J := le_max_right _ _
  have hθ' : θ≤1/100 := min_le_left _ _
  have hθa : θ≤α/4 := min_le_right _ _
  have hp : (w:ℝ)≤r^θ := by simpa only [pow_one] using hK 1 (by omega)
  have hW₁ := (hK W (le_max_left _ _)).trans
    (Real.rpow_le_rpow_of_exponent_le hr1 (show θ≤(1/20:ℝ) by linarith only [hθ']))
  have hW₂ := hp.trans (Real.rpow_le_rpow_of_exponent_le hr1 hθ')
  have hTiny' : 128*C^2*(w:ℝ)^(2*L+3)*σ≤1 := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul (hK _ hJ0) hσU hσ (by positivity))
      (show 0≤128*C^2 by positivity)
    rw [show 128*C^2*(w:ℝ)^(2*L+3)*σ=128*C^2*((w:ℝ)^(2*L+3)*σ) by ring]
    refine h.trans ?_
    rw [←Real.rpow_add hr0,show θ+ -α=θ-α by ring]
    simpa only [r,native_sqrt_power_to_population,Real.rpow_zero] using hTiny
  have hSmall := forest_branch_smallness_from_width w L σ hw1 hσ hTiny'
  have hwω : (w:ℝ)*ω≤1/16 := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hp hωU hω (by positivity)) (show (0:ℝ)≤16 by norm_num)
    have hh : 16*r^θ*r^(-α)≤1 := by
      rw [mul_assoc,←Real.rpow_add hr0,show θ+ -α=θ-α by ring]
      simpa only [r,native_sqrt_power_to_population,Real.rpow_zero] using hMin
    have he := h.trans (by simpa only [mul_assoc] using hh)
    exact (le_div_iff₀ (show (0:ℝ)<16 by norm_num)).mpr (by rw [mul_comm]; exact he)
  have hω4352 : 4352*ω≤1 := by
    have h := mul_le_mul_of_nonneg_left hωU (show (0:ℝ)≤4352 by norm_num)
    exact h.trans (by simpa only [r,native_sqrt_power_to_population,Real.rpow_zero] using hω')
  have hωP : ω^L≤r^(-3:ℝ) := by
    refine (pow_le_pow_left₀ hω hωU _).trans ?_
    rw [←Real.rpow_mul_natCast hr0.le]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hL'])
  have hBranch := forest_branch_tail_from_power r N D ω w L hr8 hNR hD hω hωP
    ((hK _ (by omega)).trans (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith only [hθ'])))
  have hChord : 2*N*(4352*ω)^L≤1/r := by
    have hP := mul_le_mul (mul_le_mul_of_nonneg_left hNR (show (0:ℝ)≤2 by norm_num))
      (pow_le_pow_left₀ (show 0≤4352*ω by positivity)
        (mul_le_mul_of_nonneg_left hωU (show (0:ℝ)≤4352 by norm_num)) L) (by positivity) (by positivity)
    refine hP.trans ?_
    apply (le_div_iff₀ hr0).mpr
    rw [mul_pow,←Real.rpow_mul_natCast hr0.le]
    rw [show 2*r^2*((4352:ℝ)^L*r^(-α*(L:ℝ)))*r=
      2*(4352:ℝ)^L*(r^3*r^(-α*(L:ℝ))) by ring,
      show r^3=r^(3:ℝ) by norm_cast,←Real.rpow_add hr0]
    simpa only [r,native_sqrt_power_to_population,Real.rpow_zero,neg_mul,sub_eq_add_neg] using hε
  exact ⟨hW₁,hW₂,hω4352,hChord,hSmall.1,hSmall.2.1,hSmall.2.2,hwω,hBranch⟩

#print axioms forest_common_hole_mixing_numeric
end
end JSP960.CriticalQuery.Predictable

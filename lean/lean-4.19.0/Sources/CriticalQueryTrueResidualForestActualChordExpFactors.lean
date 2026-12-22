module

public import CriticalQueryTrueResidualForestActualChordTotalRate
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section

theorem forest_one_plus_pow_le_exp (x : ℝ) (hx : 0≤x) (m : ℕ) :
    (1+x)^m≤Real.exp ((m:ℝ)*x) := by
  have h : 1+x≤Real.exp x := by simpa only [add_comm] using Real.add_one_le_exp x
  have h' := pow_le_pow_left₀ (by linarith : 0≤1+x) h m
  simpa only [←Real.exp_natCast_mul] using h'

theorem forest_chord_small_exponential_factors (ε δ : ℝ) (j : ℕ)
    (hε : 0≤ε) (hδ : 0≤δ) (hεj : ((8*j:ℕ):ℝ)*ε≤1/4)
    (hδj : (j:ℝ)*δ≤1/4) :
    let F := (1+ε)^(4*j)
    let L := (1+ε)^(8*j)
    let E := (j:ℝ)*δ
    1≤F ∧ F≤2 ∧ 0≤L ∧ L≤2 ∧ (1+δ)^(j-1)≤2 ∧
      0≤F*(1+E+Real.exp E*E^2)-1 ∧
      F*(1+E+Real.exp E*E^2)-1≤(16*(j:ℝ))*(ε+δ) := by
  dsimp only
  let F := (1+ε)^(4*j)
  let L := (1+ε)^(8*j)
  let E := (j:ℝ)*δ
  let T := ((4*j:ℕ):ℝ)*ε
  let U := ((8*j:ℕ):ℝ)*ε
  have hT0 : 0≤T := by unfold T; positivity
  have hU0 : 0≤U := by unfold U; positivity
  have hTU : T≤U := by unfold T U; push_cast; nlinarith
  have hT1 : T≤1/4 := hTU.trans hεj
  have hE0 : 0≤E := by unfold E; positivity
  have hExp (x : ℝ) (hx : 0≤x) (hx1 : x≤1/4) :
      Real.exp x-1≤2*x ∧ Real.exp x≤2 := by
    have hh := Real.abs_exp_sub_one_le (show |x|≤1 by rw [abs_of_nonneg hx]; linarith)
    rw [abs_of_nonneg hx] at hh
    have h := (le_abs_self _).trans hh
    exact ⟨h,by linarith⟩
  have hF0 : 1≤F := one_le_pow₀ (by linarith)
  have hF' : F≤Real.exp T := forest_one_plus_pow_le_exp ε hε _
  have hL' : L≤Real.exp U := forest_one_plus_pow_le_exp ε hε _
  have hF2 : F≤2 := hF'.trans (hExp T hT0 hT1).2
  have hL2 : L≤2 := hL'.trans (hExp U hU0 hεj).2
  have hFs : F-1≤2*T := by linarith only [hF',(hExp T hT0 hT1).1]
  have hE2 := (hExp E hE0 hδj).2
  have hδ' : ((j-1:ℕ):ℝ)*δ≤1/4 := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) hδ).trans hδj
  have hG := (forest_one_plus_pow_le_exp δ hδ (j-1)).trans
    (hExp _ (by positivity) hδ').2
  have hQE : E+Real.exp E*E^2≤2*E := by
    have h := mul_le_mul_of_nonneg_right hE2 (sq_nonneg E)
    have hEu : E≤1/4 := hδj
    nlinarith only [h,hEu,hE0,mul_nonneg hE0 (show 0≤1/4-E by linarith)]
  have hQ0 : 0≤E+Real.exp E*E^2 := by positivity
  refine ⟨hF0,hF2,(by positivity),hL2,hG,?_,?_⟩
  · have H : 1≤1+E+Real.exp E*E^2 := by linarith only [hQ0]
    exact sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hF0 H)
  · have h := mul_le_mul hF2 hQE hQ0 (by norm_num : (0:ℝ)≤2)
    change F*(1+E+Real.exp E*E^2)-1≤16*(j:ℝ)*(ε+δ)
    have hU : T=4*(j:ℝ)*ε := by unfold T; push_cast; ring
    unfold E at *
    nlinarith only [h,hFs,hU,mul_nonneg (Nat.cast_nonneg j) hε,
      mul_nonneg (Nat.cast_nonneg j) hδ]

end
end JSP960.CriticalQuery.Predictable


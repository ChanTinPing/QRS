module

public import CriticalQueryTrueResidualForestActualChordSitePower0795
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
universe u

theorem forest_chord_small_shape_budget_uniform (L : ℕ) :
    ∃ C > (0:ℝ), ∃ W : ℕ,
      ∀ (X : Type u) (r D δ ω : ℝ) (H : Finset X) (b B₁ B₂ K : ℕ),
      let N := (H.card:ℝ)
      let d := D/2
      let p := D/N
      let u := max ((B₁:ℝ)*(2/N)) ((B₂:ℝ)*(5/(3*d)))
      let ε := 2*N*(4352*ω)^L
      1≤r → r^2/8≤N → r/32≤D → p≤16/r →
      0≤ω → ε≤1/r → 0≤δ → δ≤r^(-9/10:ℝ) → u≤r^(-9/10:ℝ) →
      (K:ℝ)≤r → (K:ℝ)^2*p≤r^(-3/20:ℝ) → (K:ℝ)^2*p≤1/2 →
      (K:ℝ)^2*u≤1 → ((b+3:ℕ):ℝ)^W≤r^(1/20:ℝ) → C*r^(-17/20:ℝ)*(K:ℝ)≤1/2 →
      ∀ t : ForestShape, 0<t.mass → t.mass≤K →
      (C*r^(-17/20:ℝ))*(t.mass:ℝ)≤1/2 ∧
      ((Fintype.card (ForestPosition t):ℝ)^2*u≤1) ∧
      ((forestChordPairs t).card:ℝ)*p≤1/2 ∧
      forestLocalChordCost H t b L 7 p δ d B₁ B₂ ω≤(C*r^(-17/20:ℝ))*(t.mass:ℝ) := by
  obtain ⟨C,hC,W,hPower⟩ := forest_chord_site_power_0795 L
  refine ⟨C,hC,W,?_⟩
  intro X r D δ ω H b B₁ B₂ K
  dsimp only
  intro hr hNR hD hpU hω hεU hδ hδU huU hK hrK hKP hKU hWidth hLast t hMass htK
  let N := (H.card:ℝ)
  let d := D/2
  let p := D/N
  let u := max ((B₁:ℝ)*(2/N)) ((B₂:ℝ)*(5/(3*d)))
  let ε := 2*N*(4352*ω)^L
  let k := (t.mass:ℝ)
  have hr0 : 0<r := zero_lt_one.trans_le hr
  have hNp : 0<N := (by positivity : 0<r^2/8).trans_le hNR
  have hDp : 0<D := (by positivity : 0<r/32).trans_le hD
  have hd : r/64≤d := by unfold d; linarith only [hD]
  have hdp : 0<d := half_pos hDp
  have hp : 0≤p := by positivity
  have hu : 0≤u := (by positivity : 0≤((B₁:ℝ)*(2/N))).trans (le_max_left _ _)
  have hk : 0≤k := by positivity
  have hKK : k≤(K:ℝ) := by unfold k; exact_mod_cast htK
  have hk2 := pow_le_pow_left₀ hk hKK 2
  have hP := (mul_le_mul_of_nonneg_right hk2 hp).trans hKP
  have hU := (mul_le_mul_of_nonneg_right hk2 hu).trans hKU
  have hW := (mul_le_mul_of_nonneg_right hk2 hp).trans hrK
  have hRate := hPower r N k p u ε δ d b hr hNp hNR hd hk (hKK.trans hK) hp hpU
    hu huU (by unfold ε; positivity) hεU hδ hδU hW hWidth
  have hCost := forest_local_chord_cost_le_site_rate H t b L 7 p δ d B₁ B₂ ω
    hp hδ hdp hω hNp hMass k u rfl rfl (hP.trans (by norm_num)) hU
  refine ⟨(mul_le_mul_of_nonneg_left hKK (by positivity)).trans hLast,?_,?_,?_⟩
  · rw [forest_position_card]
    exact hU
  · have hc : ((forestChordPairs t).card:ℝ)≤k^2 := by
      unfold k
      exact_mod_cast forest_local_chord_pairs_le_mass_sq t
    exact (mul_le_mul_of_nonneg_right hc hp).trans hP
  · exact (hCost.trans (mul_le_mul_of_nonneg_left hRate hk)).trans_eq (mul_comm _ _)

#print axioms forest_chord_small_shape_budget_uniform
end
end JSP960.CriticalQuery.Predictable


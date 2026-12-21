module

public import CriticalQueryTrueResidualForestActualChordRateBox
public import CriticalQueryTrueResidualForestActualEditShapeWidth
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {X : Type*}

theorem forest_actual_chord_cost_all_small_shapes
    (H : Finset X) (t : ForestShape) (b L m B₁ B₂ K : ℕ)
    (p δ d ω R : ℝ) (hM : 0<t.mass) (hK : t.mass≤K)
    (hp : 0≤p) (hδ : 0≤δ) (hd : 0<d) (hω : 0≤ω) (hN : 0<(H.card:ℝ)) :
    let N := (H.card:ℝ)
    let k := (K:ℝ)
    let u := max ((B₁:ℝ)*(2/N)) ((B₂:ℝ)*(5/(3*d)))
    let ε := 2*N*(4352*ω)^L
    let C := 2*(((b+3)^L:ℕ):ℝ)*(5/3)+14+2*(∑ j∈range (m+2),forestChordPolylogCoeff b L j)
    k^2*p≤1/2 → k^2*u≤1 →
    ((8*(m+1):ℕ):ℝ)*ε≤1/4 → ((m+1:ℕ):ℝ)*δ≤1/4 →
    1/d≤R → k/N≤R → k*p*ε≤R → k*p*δ≤R → p≤R → u≤R →
    k*p*(k^2*p)^m≤R → (C*R)*k≤1/2 →
    (C*R)*(t.mass:ℝ)≤1/2 ∧
    ((Fintype.card (ForestPosition t):ℝ)^2*u≤1) ∧
    ((forestChordPairs t).card:ℝ)*p≤1/2 ∧
    forestLocalChordCost H t b L m p δ d B₁ B₂ ω≤(C*R)*(t.mass:ℝ) := by
  dsimp only
  intro hWin hWu hεm hδm h1 h2 h3 h4 h5 h6 h7 hLast
  let u := max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d)))
  let ε := 2*(H.card:ℝ)*(4352*ω)^L
  let C := 2*(((b+3)^L:ℕ):ℝ)*(5/3)+14+2*(∑ j∈range (m+2),forestChordPolylogCoeff b L j)
  let k := (t.mass:ℝ)
  have hk0 : 0≤k := by unfold k; positivity
  have hk : k≤(K:ℝ) := by unfold k; exact_mod_cast hK
  have hu : 0≤u := by unfold u; positivity
  have hε : 0≤ε := by unfold ε; positivity
  have hR : 0≤R := hp.trans h5
  have hC : 0≤C := by unfold C; simp only [forestChordPolylogCoeff]; positivity
  have hk2 := pow_le_pow_left₀ hk0 hk 2
  have hpK : k^2*p≤(K:ℝ)^2*p := mul_le_mul_of_nonneg_right hk2 hp
  have huK : k^2*u≤(K:ℝ)^2*u := mul_le_mul_of_nonneg_right hk2 hu
  have hwin : k^2*p≤1/2 := hpK.trans hWin
  have hwu : k^2*u≤1 := huK.trans hWu
  have h2' := (div_le_div_of_nonneg_right hk hN.le).trans h2
  have hkp := mul_le_mul_of_nonneg_right hk hp
  have h3' := (mul_le_mul_of_nonneg_right hkp hε).trans h3
  have h4' := (mul_le_mul_of_nonneg_right hkp hδ).trans h4
  have h7' := (mul_le_mul hkp (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hp) hpK m)
    (by positivity) (by positivity)).trans h7
  have hCost := forest_local_chord_cost_le_site_rate H t b L m p δ d B₁ B₂ ω hp hδ hd hω hN hM
    k u rfl rfl (hwin.trans (by norm_num)) hwu
  have hRate := forest_actual_chord_rate_box (H.card:ℝ) k p u ε δ d R b L m hN hk0 hp hu hε hδ
    hεm hδm h1 h2' h3' h4' h5 h6 h7'
  have hChord : ((forestChordPairs t).card:ℝ)≤k^2 := by
    have h := forest_local_chord_pairs_le_mass_sq t
    unfold k
    exact_mod_cast h
  refine ⟨(mul_le_mul_of_nonneg_left hk (mul_nonneg hC hR)).trans hLast,?_,
    (mul_le_mul_of_nonneg_right hChord hp).trans hwin,?_⟩
  · rw [forest_position_card]
    exact hwu
  · exact (hCost.trans (mul_le_mul_of_nonneg_left hRate hk0)).trans_eq (by
      change k*(C*R)=C*R*k
      ring)

end
end JSP960.CriticalQuery.Predictable


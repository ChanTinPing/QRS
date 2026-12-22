module

public import CriticalQueryTrueResidualForestActualChordExpFactors
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section

theorem forest_chord_site_rate_first_order
    (N k p u ε δ : ℝ) (b L j : ℕ)
    (hN : 0<N) (hk : 0≤k) (_hp : 0≤p) (hu : 0≤u)
    (hε : 0≤ε) (hδ : 0≤δ)
    (hεj : ((8*j:ℕ):ℝ)*ε≤1/4) (hδj : (j:ℝ)*δ≤1/4) :
    let B := (((b+2)^(1+16*j*L):ℕ):ℝ)
    let J := ((2*j:ℕ):ℝ)
    forestChordRatePerVertex N k p u ε δ b L j≤
      u+16*(j:ℝ)*k*p*(ε+δ)+8*((2*j*(b+2):ℕ):ℝ)*(k/N)+
        J^2*B*(p+2*u)+2*J^(2*j)*B^(2*j)*u := by
  dsimp only
  let B := (((b+2)^(1+16*j*L):ℕ):ℝ)
  let J := ((2*j:ℕ):ℝ)
  by_cases hj : j=0
  · subst j
    simpa [forestChordRatePerVertex] using hu
  rw [forestChordRatePerVertex,ite_eq_right hj]
  dsimp only
  let F := (1+ε)^(4*j)
  let ρ := (1+ε)^(8*j)
  let E := (j:ℝ)*δ
  obtain ⟨_,hF,_,hρ,hG,_,hA⟩ := forest_chord_small_exponential_factors ε δ j hε hδ hεj hδj
  have h1 : k*p*(F*(1+E+Real.exp E*E^2)-1)≤16*(j:ℝ)*k*p*(ε+δ) := by
    exact (mul_le_mul_of_nonneg_left hA (mul_nonneg hk _hp)).trans_eq (by ring)
  have h2 : k*(((2*j*(b+2):ℕ):ℝ)*F*(2/N)*(1+δ)^(j-1))≤8*((2*j*(b+2):ℕ):ℝ)*(k/N) := by
    have hP : F*(1+δ)^(j-1)≤4 := (mul_le_mul hF hG (by positivity) (by norm_num)).trans_eq (by ring)
    have hp := mul_le_mul_of_nonneg_left hP (show 0≤k*((2*j*(b+2):ℕ):ℝ)*(2/N) by positivity)
    calc
      _ = k*((2*j*(b+2):ℕ):ℝ)*(2/N)*(F*(1+δ)^(j-1)) := by ring
      _ ≤ _ := hp.trans_eq (by ring)
  have h3 : J^2*B*(p+ρ*u)≤J^2*B*(p+2*u) :=
    mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hρ hu) _) (by unfold B; positivity)
  have h4 : J^(2*j)*ρ*B^(2*j)*u≤2*J^(2*j)*B^(2*j)*u := by
    have h := mul_le_mul_of_nonneg_left hρ
      (show 0≤J^(2*j)*B^(2*j)*u by unfold J B; positivity)
    nlinarith only [h]
  exact ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans
    (le_add_of_nonneg_left hu)).trans_eq (by unfold B J; ring)

end
end JSP960.CriticalQuery.Predictable


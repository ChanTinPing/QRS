module

public import CriticalQueryTrueResidualForestActualChordTotalRate
public import CriticalQueryTrueResidualForestActualChordVisibleSiteRate
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section

def forestChordPolylogCoeff (b L j : ℕ) : ℝ :=
  let B := (((b+2)^(1+16*j*L):ℕ):ℝ)
  let J := ((2*j:ℕ):ℝ)
  1+32*(j:ℝ)+8*((2*j*(b+2):ℕ):ℝ)+3*J^2*B+2*J^(2*j)*B^(2*j)

theorem forest_actual_chord_rate_box
    (N k p u ε δ d R : ℝ) (b L m : ℕ)
    (hN : 0<N) (hk : 0≤k) (hp : 0≤p) (hu : 0≤u)
    (hε : 0≤ε) (hδ : 0≤δ) 
    (hεm : ((8*(m+1):ℕ):ℝ)*ε≤1/4) (hδm : ((m+1:ℕ):ℝ)*δ≤1/4)
    (h1 : 1/d≤R) (h2 : k/N≤R) (h3 : k*p*ε≤R)
    (h4 : k*p*δ≤R) (h5 : p≤R) (h6 : u≤R)
    (h7 : k*p*(k^2*p)^m≤R) :
    forestChordTotalSiteRate N k p u ε δ d b L m≤
      (2*(((b+3)^L:ℕ):ℝ)* (5/3)+14+2*(∑ j∈range (m+2),forestChordPolylogCoeff b L j))*R := by
  have hh (j : ℕ) (hj : j∈range (m+2)) :
      forestChordRatePerVertex N k p u ε δ b L j≤forestChordPolylogCoeff b L j*R := by
    have hj' : j≤m+1 := by have := mem_range.mp hj; omega
    have hεj : ((8*j:ℕ):ℝ)*ε≤1/4 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 8 hj') hε).trans hεm
    have hδj : (j:ℝ)*δ≤1/4 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj') hδ).trans hδm
    have hs := forest_chord_site_rate_first_order N k p u ε δ b L j hN hk hp hu hε hδ hεj hδj
    dsimp only at hs
    let B := (((b+2)^(1+16*j*L):ℕ):ℝ)
    let J := ((2*j:ℕ):ℝ)
    have hA : 16*(j:ℝ)*k*p*(ε+δ)≤(32*(j:ℝ))*R := by
      have h := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (show 0≤16*(j:ℝ) by positivity)
      nlinarith only [h]
    have hB := mul_le_mul_of_nonneg_left h2 (show 0≤8*((2*j*(b+2):ℕ):ℝ) by positivity)
    have hC : J^2*B*(p+2*u)≤(3*J^2*B)*R := by
      have h := mul_le_mul_of_nonneg_left (add_le_add h5
        (mul_le_mul_of_nonneg_left h6 (by norm_num : (0:ℝ)≤2)))
        (show 0≤J^2*B by unfold B; positivity)
      nlinarith only [h]
    have hD := mul_le_mul_of_nonneg_left h6
      (show 0≤2*J^(2*j)*B^(2*j) by unfold J B; positivity)
    refine hs.trans ?_
    unfold forestChordPolylogCoeff
    dsimp only
    change u+16*(j:ℝ)*k*p*(ε+δ)+8*((2*j*(b+2):ℕ):ℝ)*(k/N)+
          J^2*B*(p+2*u)+2*J^(2*j)*B^(2*j)*u≤_
    have he := add_le_add (add_le_add (add_le_add (add_le_add h6 hA) hB) hC) hD
    exact he.trans_eq (by unfold B J; ring)
  have hS := sum_le_sum hh
  rw [←sum_mul] at hS
  have hA := mul_le_mul_of_nonneg_left h1 (show 0≤(((b+3)^L:ℕ):ℝ)*(5/3) by positivity)
  have hB := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤4)
  have hC := mul_le_mul_of_nonneg_left h7 (by norm_num : (0:ℝ)≤3)
  unfold forestChordTotalSiteRate
  have hD := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hA hB) hS) hC)
    (by norm_num : (0:ℝ)≤2)
  refine (Eq.le ?_).trans (hD.trans_eq ?_)
  · ring
  · ring

end
end JSP960.CriticalQuery.Predictable


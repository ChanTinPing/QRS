module

public import CriticalQueryTrueResidualForestActualChordScalars
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {X : Type*}

/-- Once a moment order is fixed, no high power of the local mass is lost in
the collision terms when k² times the host edge or overlap rate is at most one. -/
theorem forest_chord_moment_linear_bound (t : ForestShape) (k p u B ρ A C : ℝ)
    (hk : k=(t.mass:ℝ)) (hk0 : 0<k) (hp : 0≤p) (hu : 0≤u)
    (hB : 0≤B) (hρ : 0≤ρ) (hA : 0≤A) (hC : 0≤C)
    (hWin : k^2*p≤1) (hWin' : k^2*u≤1) (m : ℕ) :
    let M := m+1
    (((forestChordPairs t).card.choose M:ℕ):ℝ)*(p^M*A+C*p^m) +
      ((2*M:ℕ):ℝ)^2*k^(2*M-1)*B*(p^M+ρ*u^M) +
      ((2*M:ℕ):ℝ)^(2*M)*ρ*B^(2*M)*(k*u) ≤
      k*(k*p*A+k*C+((2*M:ℕ):ℝ)^2*B*(p+ρ*u)+((2*M:ℕ):ℝ)^(2*M)*ρ*B^(2*M)*u) := by
  dsimp only
  have hChoose := forest_chord_choose_factors t k p hk hk0 hp hWin m
  have hP := (forest_chord_power_factor_bound k p hk0 hp hWin m).2
  have hU := (forest_chord_power_factor_bound k u hk0 hu hWin' m).2
  have hF : 2*(m+1)-1=2*m+1 := by omega
  rw [hF]
  let Q := ((2*(m+1):ℕ):ℝ)
  let q := (((forestChordPairs t).card.choose (m+1):ℕ):ℝ)
  change q*(p^(m+1)*A+C*p^m) +
      Q^2*k^(2*m+1)*B*(p^(m+1)+ρ*u^(m+1)) + Q^(2*(m+1))*ρ*B^(2*(m+1))*(k*u) ≤
      k*(k*p*A+k*C+Q^2*B*(p+ρ*u)+Q^(2*(m+1))*ρ*B^(2*(m+1))*u)
  have hFirst : q*(p^(m+1)*A+C*p^m)≤k^2*p*A+k^2*C := by
    have h1 := mul_le_mul_of_nonneg_right hChoose.1 hA
    have h2 := mul_le_mul_of_nonneg_right hChoose.2 hC
    change q*p^(m+1)*A≤_ at h1
    change q*p^m*C≤_ at h2
    exact (by nlinarith only [h1,h2] )
  have hSecond : Q^2*k^(2*m+1)*B*(p^(m+1)+ρ*u^(m+1))≤Q^2*B*(k*p+ρ*(k*u)) := by
    have hR := add_le_add hP (mul_le_mul_of_nonneg_left hU hρ)
    have h' := mul_le_mul_of_nonneg_left hR (mul_nonneg (sq_nonneg Q) hB)
    nlinarith only [h']
  exact (add_le_add_right (add_le_add hFirst hSecond) _).trans_eq (by ring)

end
end JSP960.CriticalQuery.Predictable


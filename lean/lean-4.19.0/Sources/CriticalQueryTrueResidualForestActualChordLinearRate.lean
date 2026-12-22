module

public import CriticalQueryTrueResidualForestActualChordLinear
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {X : Type*}

def forestChordRatePerVertex (N k p u ε δ : ℝ) (b L j : ℕ) : ℝ :=
  if j=0 then u else
  let B := ((b+2)^(1+16*j*L):ℕ)
  let ρ := (1+ε)^(8*j)
  let F := (1+ε)^(4*j)
  let E := (j:ℝ)*δ
  let A := F*(1+E+Real.exp E*E^2)-1
  let C := ((2*j*(b+2):ℕ):ℝ)*F*(2/N)*(1+δ)^(j-1)
  k*p*A+k*C+((2*j:ℕ):ℝ)^2*B*(p+ρ*u)+((2*j:ℕ):ℝ)^(2*j)*ρ*(B:ℝ)^(2*j)*u

theorem forest_chord_moment_error_le_site_rate (H : Finset X) (t : ForestShape)
    (b L j : ℕ) (p δ d : ℝ) (B₁ B₂ : ℕ) (ω : ℝ)
    (hp : 0≤p) (hδ : 0≤δ) (_hd : 0<d) (hω : 0≤ω) (hN : 0<(H.card:ℝ)) (hM : 0<t.mass)
    (k := (t.mass:ℝ)) (u := max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d))))
    (hK : k=(t.mass:ℝ)) (hU : u=max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d))))
    (hWin : k^2*p≤1) (hWin' : k^2*u≤1) :
    forestMultiChordMomentError H t b L j p δ d B₁ B₂ ω ≤
      k*forestChordRatePerVertex (H.card:ℝ) k p u (2*(H.card:ℝ)*(4352*ω)^L) δ b L j := by
  subst k
  subst u
  rw [forestMultiChordMomentError,forest_position_card,forestChordRatePerVertex]
  let k := (t.mass:ℝ)
  let u := max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d)))
  let ε := 2*(H.card:ℝ)*(4352*ω)^L
  cases j with
  | zero => simp
  | succ m =>
    dsimp only
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    let B := (((b+2)^(1+16*(m+1)*L):ℕ):ℝ)
    let ρ := (1+ε)^(8*(m+1))
    let F := (1+ε)^(4*(m+1))
    let E := ((m+1:ℕ):ℝ)*δ
    let A := F*(1+E+Real.exp E*E^2)-1
    let C := ((2*(m+1)*(b+2):ℕ):ℝ)*F*(2/(H.card:ℝ))*(1+δ)^m
    have hε : 0≤ε := by unfold ε; positivity
    have hF : 1≤F := one_le_pow₀ (by linarith)
    have hA : 0≤A := by
      have hE : 0≤E := by unfold E; positivity
      have hp' : 0≤Real.exp E*E^2 := by positivity
      have h1 : 1≤1+E+Real.exp E*E^2 := by linarith
      exact sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hF h1)
    have hC : 0≤C := by unfold C F; positivity
    have hU : 0≤u := (by positivity : 0≤(B₁:ℝ)*(2/(H.card:ℝ))).trans (le_max_left _ _)
    have hV := forest_chord_moment_linear_bound t k p u B ρ A C rfl (by unfold k; exact_mod_cast hM)
      hp hU (by unfold B; positivity) (by unfold ρ; positivity) hA hC hWin hWin' m
    have hEq :
        ((2*(m+1)*(b+2):ℕ):ℝ)*(F*((2/(H.card:ℝ))*(p*(1+δ))^m))=C*p^m := by
      rw [mul_pow]
      unfold C
      ring
    convert hV using 1
    · simp only [Nat.succ_sub_one, Nat.cast_pow]
      rw [hEq]
      simp only [B,A,F,E,k,ρ,u,ε,Nat.cast_pow]
    · rfl

end
end JSP960.CriticalQuery.Predictable


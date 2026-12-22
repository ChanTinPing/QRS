module

public import CriticalQueryTrueResidualForestActualChordLinearRate
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {X : Type*}

def forestChordTotalSiteRate (N k p u ε δ d : ℝ) (b L m : ℕ) : ℝ :=
  2*((((b+1+2:ℕ)^L:ℕ):ℝ)*(5/(3*d))+k*(4/N)+
    (∑ j ∈ range (m+2),forestChordRatePerVertex N k p u ε δ b L j)+
    3*k*p*(k^2*p)^m)

/-- All fixed moments and the explicit Bonferroni tail on a single per-site
scale. The last term gains one inverse footprint unit, not an extra full
two-root volume penalty. -/
theorem forest_local_chord_cost_le_site_rate (H : Finset X) (t : ForestShape)
    (b L m : ℕ) (p δ d : ℝ) (B₁ B₂ : ℕ) (ω : ℝ)
    (hp : 0≤p) (hδ : 0≤δ) (hd : 0<d) (hω : 0≤ω) (hN : 0<(H.card:ℝ)) (hM : 0<t.mass)
    (k : ℝ) (u : ℝ)
    (hK : k=(t.mass:ℝ)) (hU : u=max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d))))
    (hWin : k^2*p≤1) (hWin' : k^2*u≤1) :
    forestLocalChordCost H t b L m p δ d B₁ B₂ ω≤
      k*forestChordTotalSiteRate (H.card:ℝ) k p u (2*(H.card:ℝ)*(4352*ω)^L) δ d b L m := by
  have hk0 : 0≤k := by rw [hK]; positivity
  have hMoms := sum_le_sum (s:=range (m+2)) (fun j _=>
    forest_chord_moment_error_le_site_rate H t b L j p δ d B₁ B₂ ω hp hδ hd hω hN hM k u hK hU hWin hWin')
  rw [←mul_sum] at hMoms
  unfold forestLocalChordCost forestChordTotalSiteRate
  rw [←hK]
  have hCard : ((forestChordPairs t).card:ℝ)≤k^2 := by
    rw [hK,←Nat.cast_pow]
    exact_mod_cast forest_local_chord_pairs_le_mass_sq t
  have hT := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hp)
    (mul_le_mul_of_nonneg_right hCard hp) (m+1)
  have hLast : 3*(↑(#(forestChordPairs t))*p)^(m+1)≤k*(3*k*p*(k^2*p)^m) := by
    refine (mul_le_mul_of_nonneg_left hT (by norm_num)).trans_eq ?_
    rw [pow_succ]
    ring
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hMoms _) hLast)
    (by norm_num : (0:ℝ)≤2)).trans_eq ?_
  ring

end
end JSP960.CriticalQuery.Predictable


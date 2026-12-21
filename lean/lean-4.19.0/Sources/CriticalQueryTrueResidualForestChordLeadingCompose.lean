module

public import CriticalQueryTrueResidualForestChordContamAliasBound
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

theorem forest_symmetric_power_lower (ε : ℝ) (hε0 : 0≤ε) (hε1 : ε≤1) (n : ℕ) :
    2≤(1+ε)^n+(1-ε)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hMono : (1-ε)^n≤(1+ε)^n :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    simp only [pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hMono) hε0]

/-- Combining the finite all-long replacement and a cut leading product
gives an absolute error relative to the rare base probability. -/
theorem forest_leading_error_compose (old cut p ε E : ℝ) (k K m : ℕ)
    (hε0 : 0≤ε) (hε1 : ε≤1)
    (hcut : 0≤cut) (hk : k≤K)
    (hOld : (1-ε)^k*cut≤old ∧ old≤(1+ε)^k*cut)
    (hCut : |cut-p^m|≤p^m*E) :
    |old-p^m|≤p^m*((1+ε)^K*(1+E)-1) := by
  have hSym := forest_symmetric_power_lower ε hε0 hε1 k
  have hOldDiff : |old-cut|≤((1+ε)^k-1)*cut := by
    apply abs_le.mpr
    constructor
    · have h := mul_le_mul_of_nonneg_right hSym hcut
      linarith [hOld.1]
    · linarith [hOld.2]
  have hBase : 1≤1+ε := by linarith
  have hPow : (1+ε)^k≤(1+ε)^K := pow_le_pow_right₀ hBase hk
  have hPowOne : 1≤(1+ε)^K := one_le_pow₀ hBase
  have hCutUpper : cut≤p^m*(1+E) := by
    have h := (abs_le.mp hCut).2
    linarith
  calc
    _ = |(old-cut)+(cut-p^m)| := by congr 1; ring
    _ ≤ |old-cut|+|cut-p^m| := abs_add_le _ _
    _ ≤ ((1+ε)^k-1)*cut+p^m*E := add_le_add hOldDiff hCut
    _ ≤ ((1+ε)^K-1)*(p^m*(1+E))+p^m*E := by
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hPow _) hcut).trans
        (mul_le_mul_of_nonneg_left hCutUpper (sub_nonneg.mpr hPowOne))
    _ = _ := by ring
end
end JSP960.CriticalQuery.FixedSample

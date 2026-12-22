module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoChordInventory
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical
noncomputable section

/-- On the lower band, even the two-width clock can be paid after
using the same-prefix two-chord count. The factor p*h is small at
h≤2 N^(3/10), unlike on the full accepted grid. -/
theorem off_native_two_chord_lower_band_saving (N p h : ℝ)
    (hN : 0<N) (hp : 0≤p) (hh : h=N*p^2) (hBand : h≤2*N^(3/10:ℝ)) :
    p≤2*N^(-7/20:ℝ) ∧ p*h≤4*N^(-1/20:ℝ) := by
  have hN0 : 0≤N := hN.le
  have hA : 0≤N^(-7/20:ℝ) := Real.rpow_nonneg hN0 _
  have hPower : N*(N^(-7/20:ℝ))^2=N^(3/10:ℝ) := by
    have hSq : (N^(-7/20:ℝ))^2=N^(-7/10:ℝ) := by
      rw [←Real.rpow_mul_natCast hN0]
      congr 1
      norm_num
    calc
      _ = (N^(1:ℝ))*N^(-7/10:ℝ) := by rw [hSq,Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hN]; congr 1; norm_num
  have hp2 : p^2≤(2*N^(-7/20:ℝ))^2 := by
    apply (mul_le_mul_iff_right₀ hN).mp
    rw [←hh,mul_pow]
    calc
      _ ≤ 2*N^(3/10:ℝ) := hBand
      _ ≤ 2^2*N^(3/10:ℝ) := by gcongr; norm_num
      _ = _ := by rw [←hPower]; ring
  have hp' : p≤2*N^(-7/20:ℝ) := by
    by_contra! hgt
    have hA' : 0<N^(-7/20:ℝ) := Real.rpow_pos_of_pos hN _
    have hProd := mul_pos (sub_pos.mpr hgt) (show 0<p+2*N^(-7/20:ℝ) by linarith)
    nlinarith only [hProd,hp2]
  refine ⟨hp',?_⟩
  calc
    p*h ≤ (2*N^(-7/20:ℝ))*(2*N^(3/10:ℝ)) :=
      mul_le_mul hp' hBand (by rw [hh]; exact mul_nonneg hN0 (pow_nonneg hp _)) (by positivity)
    _ = 4*N^(-1/20:ℝ) := by
      calc
        _ = 4*(N^(-7/20:ℝ)*N^(3/10:ℝ)) := by ring
        _ = _ := by rw [←Real.rpow_add hN]; congr 2; norm_num

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

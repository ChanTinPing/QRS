module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoExtraActualTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Convert the *signed* real full-gate pairing envelope of 5fa §3
to the existing harmonic accepted grid. The cancellations are
internal to that input; a positive disjoint certificate is never
used to assert it. At h≥N^.3 the remaining exponent is 59/40,
or 59/40+ν with a polynomial envelope N^ν. -/
theorem off_native_thick_signed_harmonic_step
    (N h M A D ν : ℝ) (hN : 1≤N) (hM : 0<M) (hA : 0≤A)
    (hBand : N^(3/10:ℝ)≤h)
    (hMass : M≤N^(3/2:ℝ)*h^(1/2:ℝ))
    (hSigned : |D|≤A*N^(1/2+ν:ℝ)*h^(-9/4:ℝ)) :
    |D|≤(A/M)*N^(59/40+ν:ℝ) := by
  have hn : 0<N := by linarith
  have hh : 0<h := (Real.rpow_pos_of_pos hn _).trans_le hBand
  have hh' : h^(-7/4:ℝ)≤N^(-21/40:ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn _) hBand
      (by norm_num : (-7/4:ℝ)≤0)).trans_eq ?_
    rw [←Real.rpow_mul hn.le]
    congr 1
    norm_num
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hM).mpr
  calc
    |D| * M ≤ (A*N^(1/2+ν:ℝ)*h^(-9/4:ℝ))*(N^(3/2:ℝ)*h^(1/2:ℝ)) :=
      mul_le_mul hSigned hMass hM.le (by positivity)
    _ = A*N^(2+ν:ℝ)*h^(-7/4:ℝ) := by
      calc
        _ = A*(N^(1/2+ν:ℝ)*N^(3/2:ℝ))*(h^(-9/4:ℝ)*h^(1/2:ℝ)) := by ring
        _ = _ := by rw [←Real.rpow_add hn,←Real.rpow_add hh]; congr 2 <;> ring
    _ ≤ A*N^(2+ν:ℝ)*N^(-21/40:ℝ) := mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = _ := by rw [mul_assoc,←Real.rpow_add hn]; congr 2; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

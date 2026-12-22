module

public import TrueFourCycleIndependentOffFreshVisitCardExact
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set
noncomputable section

/-- Preserve the exact atom factor on both systems. The two ordinary
named failures add at most 2ρ to the relative error, with no square
or amplification by atom cancellation, including atom factor zero. -/
theorem off_fresh_attach_two_terminal_errors
    (A M L R α ε ρ : ℝ)
    (hM : 0≤M) (hα : 0≤α)
    (hL : L∈Icc 0 1) (hR : R∈Icc 0 1)
    (hLR : |L-1|≤ρ ∧ |R-1|≤ρ)
    (hRows : |A-M|≤ε*M) :
    |α*(A*(L*R))-α*M|≤(ε+2*ρ)*(α*M) := by
  have hT : L*R∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hL.1 hR.1,((mul_le_of_le_one_left hR.1 hL.2).trans hR.2)⟩
  have hTR := off_fresh_two_terminal_factor_loss L R ρ hL hR hLR.1 hLR.2
  have hRowsPos : 0≤ε*M := (abs_nonneg _).trans hRows
  rw [←mul_sub,abs_mul,abs_of_nonneg hα]
  have hFinal : |A*(L*R)-M|≤(ε+2*ρ)*M := by
    rw [show A*(L*R)-M=(L*R)*(A-M)+M*(L*R-1) by ring]
    calc
      _ ≤ |(L*R)*(A-M)|+|M*(L*R-1)| := abs_add_le _ _
      _ = (L*R)*|A-M|+M*|L*R-1| := by
        rw [abs_mul (L*R),abs_mul M,abs_of_nonneg hT.1,abs_of_nonneg hM]
      _ ≤ ε*M+M*(2*ρ) := add_le_add
        ((mul_le_mul_of_nonneg_left hRows hT.1).trans (by simpa using mul_le_mul_of_nonneg_right hT.2 hRowsPos))
        (mul_le_mul_of_nonneg_left hTR hM)
      _ = _ := by ring
  calc
    _ ≤ α*((ε+2*ρ)*M) := mul_le_mul_of_nonneg_left hFinal hα
    _ = _ := by ring

#print axioms off_fresh_attach_two_terminal_errors
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

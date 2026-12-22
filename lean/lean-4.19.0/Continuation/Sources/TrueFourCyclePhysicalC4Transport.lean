module

public import TrueFourCycleIndependentTwoSidedLinearBudget
public import TrueFourCycleIndependentTwoSidedSignedHost
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open scoped BigOperators Classical
noncomputable section

/-- Compare on a single occupied roster with the same forecast centre.
The last norm counts each physical edge once. -/
theorem physical_c4_transport
    (n : ℕ) (g : Graph) (f k : CutEdge g→ℝ) (p : ℝ)
    {q δ a c U R d₂ : ℝ}
    (hq₀ : 0≤q) (hδ₀ : 0≤δ) (ha₀ : 0≤a) (hc₀ : 0≤c)
    (hU₀ : 0≤U) (hR₀ : 0≤R) (hd₂ : 0≤d₂)
    (hK : ∀ e,|k e-f e|≤δ)
    (hData :
      let B : Matrix (Fin n) (Fin n) ℝ := signedCenter (twoSidePhysicalMatrix n g f) p
      (∀ u v,|B u v|≤q) ∧
      (∀ u,|(B^2) u u|≤a) ∧ (∀ u v,u≠v → |(B^2) u v|≤c) ∧
      (∀ u,twoSideRowMass B u≤U) ∧
      (∀ u, twoSideRowMass (twoSidePhysicalMatrix n g (fun e=>k e-f e)) u≤R) ∧
      (∀ u v : Fin n,u≠v → signedSquare (prefixAdjacency g) u v≤d₂)) :
    8*|signedC4 (signedCenter (twoSidePhysicalMatrix n g k) p)-
        signedC4 (signedCenter (twoSidePhysicalMatrix n g f) p)|≤
      2*twoSideTransportCoefficient q δ a c U R d₂*(∑ e,|k e-f e|) := by
  let B : Matrix (Fin n) (Fin n) ℝ := signedCenter (twoSidePhysicalMatrix n g f) p
  let E := twoSidePhysicalMatrix n g (fun e=>k e-f e)
  obtain ⟨hq,ha,hc,hU,hR,hD⟩ := hData
  have hAdd : B+E=(signedCenter (twoSidePhysicalMatrix n g k) p : Matrix (Fin n) (Fin n) ℝ) := by
    ext u v
    rw [Matrix.add_apply]
    change B u v+twoSidePhysicalMatrix n g (fun e=>k e-f e) u v=_
    rw [two_side_physical_matrix_sub,Matrix.sub_apply]
    by_cases huv : u=v
    · subst v
      simp [B,signedCenter,two_side_physical_matrix_diag]
    · simp only [B,signedCenter,ite_eq_right huv,sub_zero]
      ring
  have hSym (u v : Fin n) : B u v=B v u := by
    by_cases h : u=v
    · subst v
      rfl
    · simp [B,signedCenter,h,Ne.symm h,two_side_physical_matrix_symm n g f u v]
  have hEd (u v : Fin n) : |E u v|≤δ := by
    unfold E twoSidePhysicalMatrix
    split
    · exact hK _
    · simpa using hδ₀
  have hL := two_side_signedC4_finite_linear B E (twoSidePhysicalMask n g)
    hSym (two_side_physical_matrix_symm n g _)
    (fun u=>by simp [B,signedCenter,two_side_physical_matrix_diag])
    (two_side_physical_matrix_diag n g _)
    (fun u v=>two_side_matrix_respects_mask n g _ u v)
    hq₀ hδ₀ ha₀ hc₀ hR₀ hd₂ hq hEd ha hc hU hR
    (fun u v huv=>by rw [two_side_mask_codegree]; exact hD u v huv)
  have hCoeff : 0≤twoSideTransportCoefficient q δ a c U R d₂ := by
    unfold twoSideTransportCoefficient
    positivity
  rw [hAdd] at hL
  exact hL.trans ((mul_le_mul_of_nonneg_left (two_side_physical_matrix_mass_le n g _) hCoeff).trans_eq
    (by ring))

#print axioms physical_c4_transport
end
end JSP960.TrueFourCycle

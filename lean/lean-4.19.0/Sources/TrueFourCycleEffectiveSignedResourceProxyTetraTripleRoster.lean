module

public import TrueFourCycleEffectiveSignedResourceProxyTripleCommon
public import TrueFourCycleEffectiveSignedResourceProxyTetraWinnerSharp
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- For one fixed disabled seed `abc`, each tetrahedron uses one tip
in the actual ordinary common-neighbor roster. Summing after the signed
half-brace has been formed retains the sharp `exp u` phase. -/
theorem effective_proxy_tetra_triple_roster
    (n r : ℕ) (g : Graph) (a b c : Fin n)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h : ¬degreeGateTripleLarge n r g)
    {D u v : ℝ} (hD : 0<D) (Ψ C : Fin n→ℝ)
    (hΨ : ∀ x∈effectiveProxyTripleTips n g a b c,
      |Ψ x|≤(1792/D^2)*Real.exp (-u)*(Real.exp (-v))^2*Real.exp u)
    (hC : ∀ x∈effectiveProxyTripleTips n g a b c,
      |C x|≤(512/D^2)*Real.exp (-v)) :
    |∑ x∈effectiveProxyTripleTips n g a b c,Ψ x|≤
       r*((1792/D^2)*Real.exp (-u)*(Real.exp (-v))^2*Real.exp u) ∧
    |∑ x∈effectiveProxyTripleTips n g a b c,C x|≤r*((512/D^2)*Real.exp (-v)) := by
  have hCap : ((effectiveProxyTripleTips n g a b c).card:ℝ)≤r :=
    by exact_mod_cast (effective_proxy_no_triple_large_tips n r g a b c hab hac hbc h).le
  have hsum (F : Fin n→ℝ) (B : ℝ) (hB : 0≤B)
      (hF : ∀ x∈effectiveProxyTripleTips n g a b c, |F x|≤B) :
      |∑ x∈effectiveProxyTripleTips n g a b c,F x|≤r*B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _x∈effectiveProxyTripleTips n g a b c,B := Finset.sum_le_sum hF
      _ = ((effectiveProxyTripleTips n g a b c).card:ℝ)*B := by
        rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCap hB
  exact ⟨hsum Ψ _ (by positivity) hΨ,hsum C _ (by positivity) hC⟩

#print axioms effective_proxy_tetra_triple_roster
end
end JSP960.TrueFourCycle


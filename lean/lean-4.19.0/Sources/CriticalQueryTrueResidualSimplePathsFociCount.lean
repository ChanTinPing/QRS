module

public import CriticalQueryTrueResidualSimplePathsLongLayer
public import CriticalQueryTrueResidualSimplePathsLateWordCount
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Relation TerminalInvariants RemovalProcess RemovalTerminalLaw BookJointSurvival
open BookPrivateCavity.SameM
noncomputable section
theorem p3_late_word_foci_count
    {n L : ℕ} {σ : ℝ} {g : Graph}
    (V F : Finset ℕ) (hF : F.card≤8) (hL : 4≤L)
    (hV : ∀ v∈V,v<n) (w : Fin n) (W : Finset (List Offer))
    (hWords : ∀ xs∈W,∃ U ∈ p3FocusBoundaryCandidates F V,U⊆V ∧ U.card≤10 ∧ ∃ (hU : ∀ v∈U,v<n)
      (P : DegreeRolePlan (U.card+L) L) (f : Fin (U.card+L)→Fin n)
      (a : Fin (U.card+L)×Fin (U.card+L)),
      f∈degreePositiveChartEmbeddings (degreeLateSeedRoles U.card L) (degreeLateBoundaryPins U hU w)
        (insert a (degreeRoleEdges P)) g ∧
      xs.map faceVerts=degreeRoleDecode P f ∧
      t4RootedTemplateCount (degreeLateSeedRoles U.card L) (degreeLateBoundaryPins U hU w)
        (insert a (degreeRoleEdges P)) g < (n:ℝ)^σ) :
    (W.card:ℝ) ≤ (2^8*3:ℝ)*(V.card+1)^2*(3*L+2:ℝ)^(3*L+2)*(n:ℝ)^σ := by
  classical
  let S := (p3FocusBoundaryCandidates F V).filter (fun U=>U⊆V ∧ U.card≤10)
  have h0 := p3_late_word_count_union (L:=L) V S (fun U hU=>by
    obtain ⟨h₁,h₂⟩:=(mem_filter.mp hU).2
    exact ⟨h₁,by omega⟩) hV w W (by
      intro xs hx
      obtain ⟨U,hU,hSub,hC,hRest⟩:=hWords xs hx
      exact ⟨U,mem_filter.mpr ⟨hU,hSub,hC⟩,hRest⟩)
  have hN := (card_filter_le (p3FocusBoundaryCandidates F V) (fun U=>U⊆V ∧ U.card≤10)).trans (p3_focus_boundary_candidates_cap F V hF)
  calc
    _ ≤ _ := h0
    _ ≤ _ := by gcongr; exact_mod_cast (by simpa only [S,mul_assoc] using hN : S.card≤2^8*3*(V.card+1)^2)

end
end JSP960.TerminalDegreeAdaptive.ManySpines


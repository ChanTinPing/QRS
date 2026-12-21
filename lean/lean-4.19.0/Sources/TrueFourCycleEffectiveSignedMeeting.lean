module

public import TrueFourCycleEffectiveSignedRow
public import TrueFourCycleEffectiveMeetingMatrixRecovered
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix
open scoped BigOperators
noncomputable section

/-- On the fixed central block the right arm can be controlled by a
single flat opening followed by a signed propagation, and conversely
for the left arm. The two directions are separate, not a symmetry
assumption on a time-dependent matrix product. -/
theorem effective_signed_meeting_opened_arm {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    (A C B F E : Matrix I I ℝ) {flat openCap prop w : ℝ}
    (hflat : 0≤flat) (hopen : 0≤openCap) (hprop : 0≤prop) (hw : 0≤w)
    (hF : ∀ i j, |F i j|≤openCap/(Fintype.card I : ℝ))
    (hBranch :
      ((∀ i j, |A i j|≤flat/(Fintype.card I : ℝ)) ∧
       (∀ j, ∑ i, |C i j|≤w) ∧ B=E*F ∧
       (∀ v, vectorTwoNorm (E *ᵥ v) ≤ prop*vectorTwoNorm v)) ∨
      ((∀ i j, |B i j|≤flat/(Fintype.card I : ℝ)) ∧
       (∀ i, ∑ j, |C i j|≤w) ∧ A=F*E ∧
       (∀ v, vectorTwoNorm (Eᵀ *ᵥ v) ≤ prop*vectorTwoNorm v)))
    (i j : I) :
    |(A*C*B) i j| ≤ ((prop*openCap)*(flat/(Fintype.card I : ℝ)))*w := by
  apply effective_resolved_meeting_entry_recovered A C B (div_nonneg hflat (by positivity)) hw _ i j
  rcases hBranch with ⟨hA,hC,rfl,hE⟩ | ⟨hB,hC,rfl,hE⟩
  · exact Or.inl ⟨hA,hC,fun j => signed_column_bound_from_right_mixing E F hopen hprop hF hE j⟩
  · exact Or.inr ⟨fun i => signed_row_bound_from_left_mixing F E hopen hprop hF hE i,hC,hB⟩

#print axioms effective_signed_meeting_opened_arm
end
end JSP960.TrueFourCycle

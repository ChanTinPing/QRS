module

public import TrueFourCycleIndependentOffShortTrueRootForkRimHost
public import TrueFourCycleIndependentOffShortSoleAliasActualOldLiteralShortExclusions
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

private theorem off_short_root_fork_list_single {α : Type*} (A : List α)
    (h : A.length=1) : ∃ x,A=[x] := by
  cases A with
  | nil => simp at h
  | cons a A =>
    have h0 : A.length=0 := by
      simp only [List.length_cons] at h
      omega
    have hA : A=[] := List.length_eq_zero_iff.mp h0
    exact ⟨a,by rw [hA]⟩

/-- A single positive move from the root cannot simultaneously
supply the second mark when the first mark is at the root:
the mark would be the omitted parent in the exact direct roster. -/
theorem off_short_true_root_fork_one_arm_impossible
    (T : Finset Offer) (d : ℕ) (x s y : ℕ) (σ τ : Offer) (g : Edge)
    (hFace : faceVerts σ={x,s,y})
    (hRim : OffShortAliasRimTrace x s [y] [(τ,g)])
    (hMark : ([(τ,g)],σ)∈degreeGateDirectRoster T d (edge x s) none) : False := by
  have hOmit := ((degree_gate_direct_roster_spec T d (edge x s) none [(τ,g)] σ).mp hMark).2.2.2.1
  apply off_short_alias_distinct_exit_single_impossible x s y σ τ g hFace hRim
  intro hEq
  apply hOmit
  simp [degreeGateWordLast,hEq]

theorem off_short_true_root_fork_actual_min_length
    (T : Finset Offer) (d : ℕ) (x s y z : ℕ) (σ : Offer)
    (A B : List ℕ) (W V : DegreeGateWord)
    (hA : OffShortAliasRimTrace x s A W) (hB : OffShortAliasRimTrace x s B V)
    (hAY : (s::A).getLast?=some y) (hBZ : (s::B).getLast?=some z)
    (hFace : faceVerts σ={x,y,z})
    (hW : (W,σ)∈degreeGateDirectRoster T d (edge x s) none)
    (hV : (V,σ)∈degreeGateDirectRoster T d (edge x s) none)
    (hNe : W≠V) : 2≤A.length+B.length := by
  have hLA := off_short_alias_rim_trace_length x s A W hA
  have hLB := off_short_alias_rim_trace_length x s B V hB
  by_contra! hShort
  rcases (show A.length=0 ∨ B.length=0 by omega) with ha|hb
  · have ha' := List.length_eq_zero_iff.mp ha
    subst A
    have hy : s=y := by simpa using hAY
    subst y
    by_cases hB0 : B.length=0
    · apply hNe
      have hW0 : W=[] := List.length_eq_zero_iff.mp hLA.symm
      have hV0 : V=[] := List.length_eq_zero_iff.mp (hLB.symm.trans hB0)
      exact hW0.trans hV0.symm
    · obtain ⟨v,rfl⟩ := off_short_root_fork_list_single B (by simp at hShort; omega)
      obtain ⟨⟨τ,g⟩,rfl⟩ := off_short_root_fork_list_single V (by simpa using hLB.symm)
      have hv : v=z := by simpa using hBZ
      subst v
      exact off_short_true_root_fork_one_arm_impossible T d x s z σ τ g hFace hB hV
  · have hb' := List.length_eq_zero_iff.mp hb
    subst B
    have hz : s=z := by simpa using hBZ
    subst z
    by_cases hA0 : A.length=0
    · apply hNe
      have hW0 : W=[] := List.length_eq_zero_iff.mp (hLA.symm.trans hA0)
      have hV0 : V=[] := List.length_eq_zero_iff.mp hLB.symm
      exact hW0.trans hV0.symm
    · obtain ⟨v,rfl⟩ := off_short_root_fork_list_single A (by simp at hShort; omega)
      obtain ⟨⟨τ,g⟩,rfl⟩ := off_short_root_fork_list_single W (by simpa using hLA.symm)
      have hv : v=y := by simpa using hAY
      subst v
      exact off_short_true_root_fork_one_arm_impossible T d x s y σ τ g
        (by simpa [Finset.pair_comm] using hFace) hA hW

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

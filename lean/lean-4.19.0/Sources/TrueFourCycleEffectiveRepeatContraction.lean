module

public import TrueFourCycleEffectiveMeetingMatrixRecovered
public import TrueFourCycleEffectiveOutputLedger
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
set_option linter.unnecessarySeqFocus false
variable {V : Type*} [Fintype V] [DecidableEq V]

def effectiveRepeatedVertexKernel (A Loop B : Matrix V V ℝ) : Matrix V V ℝ :=
  A * diagonal (fun i=>Loop i i) * B

theorem effective_repeat_contracted_loop_formula (A Loop B : Matrix V V ℝ) (u v : V) :
    effectiveRepeatedVertexKernel A Loop B u v=∑ x,A u x*Loop x x*B x v := by
  unfold effectiveRepeatedVertexKernel
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal]

theorem effective_diagonal_row_col_bound (Loop : Matrix V V ℝ) {d : ℝ}
    (h : ∀ i,|Loop i i|≤d) :
    (∀ i,∑ j,|diagonal (fun x=>Loop x x) i j|≤d) ∧
    (∀ j,∑ i,|diagonal (fun x=>Loop x x) i j|≤d) := by
  constructor
  · intro i
    simpa [Matrix.diagonal_apply,apply_ite] using h i
  · intro j
    simpa [Matrix.diagonal_apply,apply_ite,eq_comm] using h j

/-- Equality of two visited positions contracts the intervening loop
to a diagonal. If the loop is flat, a nonempty outside segment pays
the single-entry cap; if an outside arm is flat, the loop pays the cap.
Both yield q * flat rather than wasting the anchor cardinality. -/
theorem effective_closed_repeat_contraction_bound
    (A Loop B : Matrix V V ℝ) (J : Finset (V×V))
    {N d p q f : ℝ} (hN : 0<N) (hp : 0≤p) (hq : 0≤q) (hf : 0≤f)
    (hJ : (J.card:ℝ)≤N*d)
    (h : ((∀ i,|Loop i i|≤q) ∧
        (((∀ i j,|A i j|≤f/N) ∧ (∀ j,∑ i,|B i j|≤p)) ∨
         ((∀ i,∑ j,|A i j|≤p) ∧ (∀ i j,|B i j|≤f/N)))) ∨
        ((∀ i,|Loop i i|≤f/N) ∧
        (((∀ i j,|A i j|≤q) ∧ (∀ j,∑ i,|B i j|≤p)) ∨
         ((∀ i,∑ j,|A i j|≤p) ∧ (∀ i j,|B i j|≤q))))) :
    (∑ e∈J,|effectiveRepeatedVertexKernel A Loop B e.1 e.2|)≤(p*q*f)*d := by
  apply effective_closing_support_cancels_flat J
    (fun e=>effectiveRepeatedVertexKernel A Loop B e.1 e.2) hN
    (mul_nonneg (mul_nonneg hp hq) hf) hJ
  intro e _
  rcases h with ⟨hL,hArm⟩|⟨hL,hArm⟩
  · have hD := effective_diagonal_row_col_bound Loop hL
    have H := effective_resolved_meeting_entry_recovered A (diagonal fun x=>Loop x x) B
      (div_nonneg hf hN.le) hq (show _ ∨ _ from hArm.imp
        (fun h=>⟨h.1,hD.2,h.2⟩) (fun h=>⟨h.1,hD.1,h.2⟩)) e.1 e.2
    unfold effectiveRepeatedVertexKernel
    convert H using 1; ring
  · have hD := effective_diagonal_row_col_bound Loop hL
    have H := effective_resolved_meeting_entry_recovered A (diagonal fun x=>Loop x x) B
      hq (div_nonneg hf hN.le) (show _ ∨ _ from hArm.imp
        (fun h=>⟨h.1,hD.2,h.2⟩) (fun h=>⟨h.1,hD.1,h.2⟩)) e.1 e.2
    unfold effectiveRepeatedVertexKernel
    convert H using 1; ring

#print axioms effective_closed_repeat_contraction_bound
end
end JSP960.TrueFourCycle

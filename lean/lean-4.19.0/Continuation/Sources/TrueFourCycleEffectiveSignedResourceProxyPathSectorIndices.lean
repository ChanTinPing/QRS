module

public import TrueFourCycleEffectiveCovarianceSectors
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory
open scoped BigOperators Classical
noncomputable section

/-- The exact one-spoke slice contains L+1 cut positions, including
both empty-arm boundary cuts. There is no extra reversal multiplicity. -/
theorem effective_proxy_spoke_cut_sum {L : ℕ} (f : Fin (L+1)→Fin (L+1)→ℝ) :
    (∑ k : Fin (L+1),∑ l : Fin (L+1),if k.val+l.val=L then f k l else 0) =
      ∑ k : Fin (L+1),f k ⟨L-k.val,by omega⟩ := by
  apply sum_congr rfl
  intro k _
  let l : Fin (L+1) := ⟨L-k.val,by omega⟩
  rw [sum_eq_single l]
  · have H : k.val+l.val=L := by dsimp [l];omega
    simp [H,l]
  · intro j _ hj
    have H : k.val+j.val≠L := by
      intro he
      apply hj
      apply Fin.ext
      dsimp [l]
      omega
    simp [H]
  · simp

/-- The one-shared-mark slice has the exact rim index j=k−1; both
prefixes are nonempty and the right rank is j.rev. -/
theorem effective_proxy_shared_mark_cut_sum {L : ℕ} (f : Fin (L+1)→Fin (L+1)→ℝ) :
    (∑ k : Fin (L+1),∑ l : Fin (L+1),if k.val+l.val=L+1 then f k l else 0) =
      ∑ j : Fin L,f j.succ j.rev.succ := by
  rw [Fin.sum_univ_succ]
  have hZero : (∑ l : Fin (L+1),
      if (0:Fin (L+1)).val+l.val=L+1 then f 0 l else 0)=0 := by
    apply sum_eq_zero
    intro l _
    have H : (0:Fin (L+1)).val+l.val≠L+1 := by simp only [Fin.val_zero,zero_add];omega
    rw [ite_eq_right H]
  rw [hZero,zero_add]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single j.rev.succ]
  · have H : j.succ.val+j.rev.succ.val=L+1 := by
      simp only [Fin.val_succ,Fin.val_rev]
      omega
    rw [ite_eq_left H]
  · intro l _ hl
    have H : j.succ.val+l.val≠L+1 := by
      intro he
      apply hl
      apply Fin.ext
      simp only [Fin.val_succ,Fin.val_rev] at *
      omega
    rw [ite_eq_right H]
  · simp

#print axioms effective_proxy_spoke_cut_sum
#print axioms effective_proxy_shared_mark_cut_sum
end
end JSP960.TrueFourCycle

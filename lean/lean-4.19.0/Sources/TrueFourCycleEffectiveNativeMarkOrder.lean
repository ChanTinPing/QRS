module

public import TrueFourCycleEffectiveNativeProbeConstraint
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

def effectivePreviousFinMark {L : ℕ} (m : Fin L→ℝ) (t : ℝ) (j : Fin L) : ℝ :=
  if h:j.val=0 then t else m ⟨j.val-1,by omega⟩

theorem effective_ordered_mark_prefix_iff_local {L k : ℕ} (m : Fin L→ℝ) (t : ℝ) :
    EffectiveOrderedMarkPrefix m k t ↔
      ∀ j : Fin L,j.val<k→m j < effectivePreviousFinMark m t j := by
  constructor
  · intro h j hj
    by_cases h0 : j.val=0
    · rw [effectivePreviousFinMark,dite_eq_left h0]
      exact h.1 j hj
    · rw [effectivePreviousFinMark,dite_eq_right h0]
      exact h.2 _ j (by change j.val-1<j.val; omega) hj
  · intro h
    have hAll (j : ℕ) (hL : j<L) (hj : j<k) :
        m ⟨j,hL⟩ < t ∧ ∀ i : Fin L,i.val<j→m ⟨j,hL⟩ < m i := by
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        by_cases hj0 : j=0
        · subst j
          have H := h ⟨0,hL⟩ hj
          simp [effectivePreviousFinMark] at H
          refine ⟨H,fun i hi=>?_⟩
          omega
        · let p : Fin L := ⟨j-1,by omega⟩
          have hpj : p.val<j := by dsimp [p]; omega
          have hp : p.val<k := hpj.trans hj
          have hc : m ⟨j,hL⟩ < m p := by
            have H := h ⟨j,hL⟩ hj
            change m ⟨j,hL⟩ < (if _ : j=0 then t else m p) at H
            simpa only [dite_eq_right hj0] using H
          have hP := ih p.val hpj p.isLt hp
          refine ⟨hc.trans hP.1,fun i hi=>?_⟩
          by_cases he : i.val=p.val
          · rw [Fin.ext he]
            exact hc
          · exact hc.trans (hP.2 i (by dsimp [p] at he ⊢; omega))
    exact ⟨fun j hj=>(hAll j.val j.isLt hj).1,fun i j hij hj=>(hAll j.val j.isLt hj).2 i hij⟩

#print axioms effective_ordered_mark_prefix_iff_local
end
end JSP960.TrueFourCycle

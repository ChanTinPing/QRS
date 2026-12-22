module

public import TrueFourCycleEffectiveNativeProbeEntries
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

def effectiveEarlierProbeMark (ls : List EffectivePathStep) (t : ℝ) (j : ℕ)
    (_h : j<ls.length) : ℝ :=
  if h0 : j=0 then t else (ls[j-1]'(by omega)).mark

theorem effective_earlier_probe_mark_cons_succ (a : EffectivePathStep)
    (ls : List EffectivePathStep) (t : ℝ) (j : ℕ) (h : j<ls.length) :
    effectiveEarlierProbeMark (a::ls) t (j+1) (by simp; omega)=
      effectiveEarlierProbeMark ls a.mark j h := by
  cases j with
  | zero => simp [effectiveEarlierProbeMark]
  | succ j =>
    rw [effectiveEarlierProbeMark,effectiveEarlierProbeMark,dite_eq_right (by omega),dite_eq_right (by omega)]
    rfl

theorem effective_native_prefix_local_constraints (ls : List EffectivePathStep) (t : ℝ)
    (k : ℕ) (hk : k≤ls.length) :
    effectiveNativeProbePrefix ls t k=true ↔
      ∀ i (hi : i<k),(ls[i]'(hi.trans_le hk)).eligible
        (effectiveEarlierProbeMark ls t i (hi.trans_le hk))=true := by
  induction ls generalizing t k with
  | nil =>
    have hk0 : k=0 := by simpa using hk
    subst k
    simp [effectiveNativeProbePrefix]
  | cons a ls ih =>
    cases k with
    | zero => simp [effectiveNativeProbePrefix]
    | succ k =>
      have hkl : k≤ls.length := by simpa using hk
      rw [effectiveNativeProbePrefix,Bool.and_eq_true,ih a.mark k hkl]
      constructor
      · rintro ⟨ha,hrest⟩ i hi
        cases i with
        | zero => simpa [effectiveEarlierProbeMark] using ha
        | succ j =>
          have hj : j<k := by omega
          rw [List.getElem_cons_succ,effective_earlier_probe_mark_cons_succ a ls t j (hj.trans_le hkl)]
          exact hrest j hj
      · intro h
        refine ⟨?_,?_⟩
        · simpa [effectiveEarlierProbeMark] using h 0 (Nat.zero_lt_succ _)
        · intro j hj
          have H := h (j+1) (by omega)
          rw [List.getElem_cons_succ,effective_earlier_probe_mark_cons_succ a ls t j (hj.trans_le hkl)] at H
          exact H

#print axioms effective_native_prefix_local_constraints
end
end JSP960.TrueFourCycle

module

public import TrueFourCycleEffectiveNativeProbeAlignment
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- Trimming a suffix of an effective causal path can change the
endpoint query only if the whole retained prefix remained eligible. -/
theorem effective_normalized_path_take_eq_of_prefix_bad
    (ls : List EffectivePathStep) (t : ℝ) (d : ℕ)
    (h : effectiveNativeProbePrefix ls t d=false) :
    normalizedEffectivePath (ls.take d) t=normalizedEffectivePath ls t := by
  induction d generalizing ls t with
  | zero => simp [effectiveNativeProbePrefix] at h
  | succ d ih =>
    cases ls with
    | nil => simp [normalizedEffectivePath]
    | cons a ls =>
      by_cases he : a.eligible t=true
      · have h' : effectiveNativeProbePrefix ls a.mark d=false := by
          simpa [effectiveNativeProbePrefix,he] using h
        simp [List.take_succ_cons,normalizedEffectivePath,ih ls a.mark h']
      · have hf : a.eligible t=false := Bool.eq_false_of_not_eq_true he
        simp [List.take_succ_cons,normalizedEffectivePath,hf]

theorem effective_endpoint_take_eq_of_prefix_bad
    (D : ℝ) (ls : List EffectivePathStep) (t : ℝ) (d : ℕ)
    (h : effectiveNativeProbePrefix ls t d=false) :
    effectivePathEndpoint D (ls.take d) t=effectivePathEndpoint D ls t := by
  unfold effectivePathEndpoint
  rw [effective_normalized_path_take_eq_of_prefix_bad ls t d h]

/-- The left endpoint discrepancy forces the original named marks into
one fixed decreasing order. There is no union over logical marker
locations in this implication. -/
theorem effective_left_truncation_forces_order {L d : ℕ} (hd : d≤L)
    (P : SeparatedEffectivePath L) (t : ℝ)
    (hm : effectivePathEndpoint (P.spokeDeaths 0) (P.leftSteps.take d) t ≠
        effectivePathEndpoint (P.spokeDeaths 0) P.leftSteps t) :
    EffectiveOrderedMarkPrefix P.factorMarks d t := by
  have hp : effectiveNativeProbePrefix P.leftSteps t d=true := by
    by_contra h
    exact hm (effective_endpoint_take_eq_of_prefix_bad _ _ _ _ (Bool.eq_false_of_not_eq_true h))
  exact ((effective_left_prefix_fin_constraints hd P t).mp hp).1

#print axioms effective_left_truncation_forces_order
end
end JSP960.TrueFourCycle

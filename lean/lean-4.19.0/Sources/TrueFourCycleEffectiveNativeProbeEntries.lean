module

public import TrueFourCycleEffectivePathExpansion
public import TrueFourCycleEffectiveProbeMarginals
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
noncomputable section

/-- Literal Boolean acceptance-eligibility prefix of the recovered
effective path evaluator, rather than a freshly sampled probe. -/
def effectiveNativeProbePrefix : List EffectivePathStep→ℝ→ℕ→Bool
  | _,_,0 => true
  | [],_,_+1 => false
  | a::ls,t,k+1 => a.eligible t && effectiveNativeProbePrefix ls a.mark k

theorem effective_native_probe_entry_is_bool
    (ls : List EffectivePathStep) (t : ℝ) (k : ℕ) (hk : k≤ls.length) :
    (weightedPathProbeEntries ls t)[k]'(by rw [weightedPathProbeEntries_length]; omega) =
      pathBoolWeight (effectiveNativeProbePrefix ls t k) := by
  induction ls generalizing t k with
  | nil =>
    have hk0 : k=0 := by simpa using hk
    subst k
    norm_num [weightedPathProbeEntries,effectiveNativeProbePrefix,pathBoolWeight]
  | cons a ls ih =>
    cases k with
    | zero => simp [weightedPathProbeEntries,effectiveNativeProbePrefix,pathBoolWeight]
    | succ k =>
      simp only [weightedPathProbeEntries,effectiveNativeProbePrefix,List.getElem_cons_succ,
        List.getElem_map,pathBoolWeight_and]
      rw [ih a.mark k (by simpa using hk)]

theorem effective_native_full_probe_entry_is_bool
    (D : ℝ) (ls : List EffectivePathStep) (t : ℝ) (k : ℕ) (hk : k≤ls.length) :
    (fullEffectivePathPrefixes D ls t)[k]'(by
      simp only [fullEffectivePathPrefixes,List.length_map,weightedPathProbeEntries_length]; omega) =
      pathBoolWeight (decide (t<D) && effectiveNativeProbePrefix ls t k) := by
  simp only [fullEffectivePathPrefixes,List.getElem_map,pathBoolWeight_and]
  rw [effective_native_probe_entry_is_bool _ _ _ hk]

#print axioms effective_native_full_probe_entry_is_bool
end
end JSP960.TrueFourCycle

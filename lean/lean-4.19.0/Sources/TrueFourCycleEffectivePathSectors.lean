module

public import TrueFourCycleEffectivePathIntegrable
@[expose] public section

/-! Exact covariance sectors for a separated path under one specified
heterogeneous product probability law. No independent reference root
is silently assigned to a physically shared spoke or factor. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
open scoped BigOperators
noncomputable section

theorem effectivePathEndpoint_fin_probe {L : ℕ} (D : ℝ) (ls : List EffectivePathStep)
    (hlen : ls.length = L) (s : ℝ) :
    pathBoolWeight (effectivePathEndpoint D ls s) =
      ∑ k : Fin (L+1), (-1:ℝ)^k.val *
        (pathBoolWeight (decide (s < D))*effectivePathProbe k.val ls s) := by
  let ps := fullEffectivePathPrefixes D ls s
  have h := effectivePathEndpoint_exact_prefix_sum D ls s
  change _ = ∑ k : Fin ps.length, (-1:ℝ)^k.val*ps.get k at h
  let ws := weightedPathProbeEntries ls s
  let A := pathBoolWeight (decide (s < D))
  have hp : ps = List.ofFn (fun k : Fin (L+1) => A*effectivePathProbe k.val ls s) := by
    apply List.ext_getElem
    · simp [ps,fullEffectivePathPrefixes,weightedPathProbeEntries_length,hlen]
    · intro j hj hq
      have hj' : j < ws.length := by
        simpa only [ps,fullEffectivePathPrefixes,List.length_map,ws] using hj
      have hh := weighted_path_get_eq_probe ls s ⟨j,hj'⟩
      simp only [List.get_eq_getElem] at hh
      simp only [ps,fullEffectivePathPrefixes,List.getElem_map,List.getElem_ofFn,A]
      exact congrArg (pathBoolWeight (decide (s < D))* ·) hh
  rw [hp] at h
  refine h.trans ?_
  refine Fintype.sum_equiv (Fin.castOrderIso List.length_ofFn).toEquiv _ _ fun i => ?_
  simp only [List.get_eq_getElem,List.getElem_ofFn]
  rfl

def effectiveLeftEndpoint (L : ℕ) (s : ℝ) (x : EffectivePathKey → ℝ) : ℝ :=
  let P := SeparatedEffectivePath.ofTape L x
  pathBoolWeight (effectivePathEndpoint (P.spokeDeaths 0) P.leftSteps s)

def effectiveRightEndpoint (L : ℕ) (t : ℝ) (x : EffectivePathKey → ℝ) : ℝ :=
  let P := SeparatedEffectivePath.ofTape L x
  pathBoolWeight (effectivePathEndpoint (P.spokeDeaths (Fin.last L)) P.rightSteps t)

theorem effective_left_endpoint_sum (L : ℕ) (s : ℝ) (x : EffectivePathKey → ℝ) :
    effectiveLeftEndpoint L s x =
      ∑ i : Fin (L+1), (-1:ℝ)^i.val*effectiveLeftTerm L i.val s x := by
  apply effectivePathEndpoint_fin_probe
  simp [SeparatedEffectivePath.leftSteps]

theorem effective_right_endpoint_sum (L : ℕ) (s : ℝ) (x : EffectivePathKey → ℝ) :
    effectiveRightEndpoint L s x =
      ∑ i : Fin (L+1), (-1:ℝ)^i.val*effectiveRightTerm L i.val s x := by
  apply effectivePathEndpoint_fin_probe
  simp [SeparatedEffectivePath.rightSteps]

theorem effective_real_product_path_covariance_exact_sectors
    (L : ℕ) (s t : ℝ) (law : EffectivePathKey → Measure ℝ)
    [∀ z, IsProbabilityMeasure (law z)] :
    let Z := effectiveLeftReadRange L
    let ν := Measure.pi (fun i : Z => law i.val)
    let F (i : Fin (L+1)) (x : Z → ℝ) :=
      effectiveLeftTerm L i.val s (extendEffectiveKeyRead Z x)
    let G (j : Fin (L+1)) (x : Z → ℝ) :=
      effectiveRightTerm L j.val t (extendEffectiveKeyRead Z x)
    effectiveReadCov ν
      (fun x => effectiveLeftEndpoint L s (extendEffectiveKeyRead Z x))
      (fun x => effectiveRightEndpoint L t (extendEffectiveKeyRead Z x)) =
      ∑ i : Fin (L+1), ∑ j : Fin (L+1), (-1:ℝ)^(i.val+j.val) *
        (if i.val+j.val < L then 0 else
          if L+2 ≤ i.val+j.val then -((∫ x,F i x ∂ν)*(∫ x,G j x ∂ν))
          else effectiveReadCov ν (F i) (G j)) := by
  intro Z ν F G
  have hF (i : Fin (L+1)) : Measurable (F i) :=
    measurable_effectiveLeftTerm _ (measurable_extendEffectiveKeyRead Z) _ _ _
  have hG (j : Fin (L+1)) : Measurable (G j) :=
    measurable_effectiveRightTerm _ (measurable_extendEffectiveKeyRead Z) _ _ _
  have hf01 (i : Fin (L+1)) (x : Z → ℝ) : F i x = 0 ∨ F i x = 1 :=
    effectiveLeftTerm_eq_zero_or_one _ _ _ _
  have hg01 (j : Fin (L+1)) (x : Z → ℝ) : G j x = 0 ∨ G j x = 1 :=
    effectiveRightTerm_eq_zero_or_one _ _ _ _
  have hFi (i : Fin (L+1)) : Integrable (F i) ν :=
    integrable_effective_path_bit ν (hF i) (hf01 i)
  have hGi (j : Fin (L+1)) : Integrable (G j) ν :=
    integrable_effective_path_bit ν (hG j) (hg01 j)
  have hFGi (i j : Fin (L+1)) : Integrable (fun x => F i x*G j x) ν := by
    apply integrable_effective_path_bit ν ((hF i).mul (hG j))
    intro x
    rcases hf01 i x with h|h <;> rcases hg01 j x with h'|h' <;> norm_num [h,h']
  have hsep (i j : Fin (L+1)) (h : i.val+j.val < L) : effectiveReadCov ν (F i) (G j) = 0 := by
    apply effective_path_full_tape_disjoint_covariance h
    · intro z hz
      simp only [Z,effective_left_read_membership] at hz ⊢
      rcases hz with ⟨h0,hi⟩|⟨h0,hi⟩
      · exact Or.inl ⟨h0,by omega⟩
      · exact Or.inr ⟨h0,by omega⟩
    · intro z hz
      simp only [effective_right_read_membership] at hz
      simp only [Z,effective_left_read_membership]
      rcases hz with ⟨h0,_,hi⟩|⟨h0,_,hi⟩
      · exact Or.inl ⟨h0,hi⟩
      · exact Or.inr ⟨h0,hi⟩
  have hOverlap (i j : Fin (L+1)) (h : L+2 ≤ i.val+j.val) :
      effectiveReadCov ν (F i) (G j) = -((∫ x,F i x ∂ν)*(∫ x,G j x ∂ν)) := by
    have hzero (x : Z → ℝ) : F i x*G j x = 0 :=
      effective_joint_term_zero_two_shared_factors (Nat.le_of_lt_succ i.isLt)
        (Nat.le_of_lt_succ j.isLt) h s t _
    simp only [effectiveReadCov,hzero,integral_zero,zero_sub]
  simp_rw [effective_left_endpoint_sum,effective_right_endpoint_sum]
  change effectiveReadCov ν (fun x => ∑ i, (-1:ℝ)^i.val*F i x)
    (fun x => ∑ j, (-1:ℝ)^j.val*G j x) = _
  rw [effective_path_covariance_only_meeting ν F G hFi hGi hFGi hsep]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.val+j.val < L
  · rw [ite_eq_right (Nat.not_le_of_gt h),ite_eq_left h,mul_zero]
  · rw [ite_eq_left (Nat.le_of_not_gt h),ite_eq_right h]
    by_cases h' : L+2 ≤ i.val+j.val
    · rw [ite_eq_left h',hOverlap i j h']
    · rw [ite_eq_right h']

end
end JSP960.TrueFourCycle

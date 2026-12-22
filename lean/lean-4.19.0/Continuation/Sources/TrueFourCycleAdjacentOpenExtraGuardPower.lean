module

-- Source-only: exact one-good-event finish, no independent loss assumption.
public import TrueFourCycleAdjacentOpenGuardedClose
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open scoped Topology Classical
noncomputable section

/-- Any additional same-prefix guard can cover the remaining three
debts (positive physical replay, private rest, and centered Gram).
Away from that guard, use the literal score itself as the debt rather
than conditioning the actual law. -/
theorem native_adjacent_open_tail_of_guarded_power
    (keep : (n : ℕ)→PrefixTrace (lowerCommonSteps n)→Bool)
    (hKeep : Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun h=> !keep n h)) atTop (𝓝 0))
    (C σ : ℝ) (hσ : 0<σ)
    (hB : ∀ᶠ n : ℕ in atTop,∀ h : PrefixTrace (lowerCommonSteps n),
      higherOffNativeKeep n h=true → keep n h=true →
      |cycleFold (nativeAdjacentOpenAllRim n (host (physicalCompleteGraph n) h))|≤
        4*(nativeAdjacentGenuineTransferDebt n h+C*(n:ℝ)^(3/2-σ)))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun h=>decide (ε≤|prefixAdjacentOpenNormalized n (host (physicalCompleteGraph n) h)|)))
      atTop (𝓝 0) := by
  let F (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) :=
    |cycleFold (nativeAdjacentOpenAllRim n (host (physicalCompleteGraph n) h))|
  let Z (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) :=
    if keep n h then C*(n:ℝ)^(3/2-σ) else F n h
  refine native_adjacent_open_tail_of_remaining_debts Z ?_ ?_ ε hε
  · intro δ hδ
    have hPow : Tendsto (fun n : ℕ=>C*(n:ℝ)^(-σ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using!
        ((tendsto_rpow_neg_atTop hσ).comp
          (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul C
    have hSmall := hPow.eventually (eventually_lt_nhds hδ)
    refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hKeep
    · unfold prob
      exact Finset.sum_nonneg (fun h hh=>mul_nonneg ((prefixLaw _ _ _).weight_nonneg h hh)
        (by unfold bit; split <;> norm_num))
    · filter_upwards [hSmall,eventually_ge_atTop (1:ℕ)] with n hN hn
      have hn₀ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      have he : C*(n:ℝ)^(3/2-σ)<δ*(n:ℝ)^(3/2:ℝ) := by
        have hb := mul_lt_mul_of_pos_right hN (Real.rpow_pos_of_pos hn₀ (3/2:ℝ))
        rw [mul_assoc,←Real.rpow_add hn₀,show -σ+(3/2:ℝ)=3/2-σ by ring] at hb
        exact hb
      apply prob_mono_on
      intro h _ hh
      by_cases hg : keep n h=true
      · have hz : δ*(n:ℝ)^(3/2:ℝ)≤C*(n:ℝ)^(3/2-σ) := by
          simpa only [Z,ite_eq_left hg] using of_decide_eq_true hh
        exact (not_le_of_gt he hz).elim
      · simp [Bool.eq_false_of_not_eq_true hg]
  · filter_upwards [hB] with n hN
    intro h hh
    by_cases hg : keep n h=true
    · simpa only [Z,ite_eq_left hg] using hN h hh hg
    · have hF : 0≤F n h := abs_nonneg _
      have hR : 0≤nativeAdjacentGenuineTransferDebt n h := abs_nonneg _
      change F n h≤4*(nativeAdjacentGenuineTransferDebt n h+Z n h)
      rw [show Z n h=F n h by simp [Z,hg]]
      linarith only [hF,hR]

#print axioms native_adjacent_open_tail_of_guarded_power
end
end JSP960.TrueFourCycle

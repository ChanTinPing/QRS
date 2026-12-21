module

public import BookJointSurvivalPhysicalStripeTransfer
@[expose] public section

/-! Metric formulation of the two coefficient thresholds: the
normalized actual maximum common-neighbor count tends to two in
probability. The sole probabilistic input is the common live-row
stopping estimate. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly JSP960.CodegreeAsymptotic Filter
open scoped Topology BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def maximumCodegree (U : Finset ℕ) (g : Graph) : ℕ :=
  (U.powersetCard 2).sup (fun A => (commonNeighbors U A (fun x y => edge x y ∈ g)).card)

theorem actual_codegree_prob_eq_max (T : Finset Offer) (g : Graph) (n k : ℕ) (hk : 0 < k) :
    actualCodegreeProbability T g n k = prob (actualRankLaw T)
      (fun r => decide (k ≤ maximumCodegree (Finset.range n) (actualRankTerminal T g r))) := by
  rw [actualCodegreeProbability_eq_sum]
  unfold prob
  apply Finset.sum_congr rfl
  intro r _
  have ha : k ≤ maximumCodegree (Finset.range n) (actualRankTerminal T g r) ↔
      ∃ A ∈ (Finset.range n).powersetCard 2,
        k ≤ (commonNeighbors (Finset.range n) A (fun x y => edge x y ∈ actualRankTerminal T g r)).card :=
    Finset.le_sup_iff hk
  by_cases hp : k ≤ maximumCodegree (Finset.range n) (actualRankTerminal T g r)
  · rw [ite_eq_left (ha.mp hp)]
    simp only [hp,decide_true,bit,ite_true,mul_one]
  · have hh := (not_congr ha).mp hp
    rw [ite_eq_right hh]
    simp only [hp,decide_false,bit,Bool.false_eq_true,ite_false,mul_zero]

def codegreeScale (n : ℕ) : ℝ := Real.log n / Real.log (Real.log n)

theorem codegreeScale_atTop : Tendsto codegreeScale atTop atTop := by
  have hLog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hLogLog := Real.tendsto_log_atTop.comp hLog
  have hZero := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hLog
  apply tendsto_atTop.mpr
  intro b
  have hB : 0 < max b 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hSmall := hZero.eventually_lt_const (inv_pos.mpr hB)
  filter_upwards [hSmall,hLog.eventually_gt_atTop (0:ℝ),hLogLog.eventually_gt_atTop (0:ℝ)]
    with n hs hpos hd
  change Real.log (Real.log (n:ℝ)) / Real.log (n:ℝ) < (max b 1)⁻¹ at hs
  change (0:ℝ) < Real.log (n:ℝ) at hpos
  change (0:ℝ) < Real.log (Real.log (n:ℝ)) at hd
  apply (le_max_left b 1).trans
  unfold codegreeScale
  apply (le_div_iff₀ hd).mpr
  have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hpos).mp hs) hB
  rw [←mul_assoc,mul_inv_cancel₀ hB.ne',one_mul] at h
  exact h.le

theorem eventually_tip_floor_positive {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 0 < tipCount c n :=
  (codegreeScale_atTop.const_mul_atTop hc).eventually_ge_atTop 1 |>.mono fun _ h =>
    Nat.floor_pos.mpr h

theorem finite_prob_or_bound {W : Type*} (D : OutcomeLaw W) (P Q : W → Bool) :
    prob D (fun w => P w || Q w) ≤ prob D P+prob D Q := by
  unfold prob
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg _ hz)
  cases hp : P z <;> cases hq : Q z <;> norm_num [hp,hq,bit]

set_option maxHeartbeats 950000 in
theorem physical_normalized_max_codegree_tendsto_two_from_live_rows {a : ℝ}
    (ha : 0 < a) (haThin : a ≤ 2*sharedCutEta)
    (hRows : Tendsto (fun n => trackingHit (physicalCompleteOffers n) ∅
      (fun v => lowerCommonSteps n ≤ v.index)
      (fun v => ¬canonicalLiveRowGuard n ((n:ℝ)^(-a)) v.index v.graph)
      (lowerCommonSteps n) (physicalCompleteTrackingState n)) atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), Tendsto (fun n => prob (actualRankLaw (physicalCompleteOffers n)) (fun r =>
      decide (ε ≤ |(maximumCodegree (Finset.range n) (actualRankTerminal (physicalCompleteOffers n)
        (physicalCompleteGraph n) r):ℝ)/codegreeScale n-2|))) atTop (𝓝 0) := by
  intro ε hε
  let cL := max 1 (2-ε/2)
  let cH := 2+ε/2
  have hcL : 0 < cL := zero_lt_one.trans_le (le_max_left _ _)
  have hcL2 : cL < 2 := max_lt (by norm_num) (by linarith)
  have hcH2 : 2 < cH := by unfold cH; linarith
  have hcH : 0 < cH := by linarith
  have hGap : 0 < cL-(2-ε) := by
    have h := le_max_right (1:ℝ) (2-ε/2)
    change 2-ε/2 ≤ cL at h
    linarith
  let T := physicalCompleteOffers
  let G := physicalCompleteGraph
  let D (n : ℕ) := actualRankLaw (T n)
  let X (n : ℕ) (r : ActualRank (T n)) := maximumCodegree (Finset.range n) (actualRankTerminal (T n) (G n) r)
  let L (n : ℕ) (r : ActualRank (T n)) := decide (tipCount cL n ≤ X n r)
  let H (n : ℕ) (r : ActualRank (T n)) := decide (tipCount cH n ≤ X n r)
  obtain ⟨hLow,hHigh⟩ := physical_complete_maximum_codegree_from_live_rows hcL hcL2 hcH2 ha haThin hRows
  have hL : Tendsto (fun n => prob (D n) (L n)) atTop (𝓝 1) := by
    apply hLow.congr'
    exact (eventually_tip_floor_positive hcL).mono fun n hn => actual_codegree_prob_eq_max _ _ _ _ hn
  have hH : Tendsto (fun n => prob (D n) (H n)) atTop (𝓝 0) := by
    apply hHigh.congr'
    exact (eventually_tip_floor_positive hcH).mono fun n hn => actual_codegree_prob_eq_max _ _ _ _ hn
  have hMinus : Tendsto (fun n => prob (D n) (fun r => !L n r)) atTop (𝓝 0) := by
    have h := hL.const_sub 1
    rw [sub_self] at h
    apply h.congr
    intro n
    have hh := actual_gate_probability_complement (D n) (L n)
    linarith only [hh]
  have hSum := hMinus.add hH
  rw [add_zero] at hSum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum
  · exact Eventually.of_forall fun n => by
      unfold prob
      exact Finset.sum_nonneg fun r hr => mul_nonneg ((D n).weight_nonneg r hr) (by unfold bit; split <;> norm_num)
  · filter_upwards [codegreeScale_atTop.eventually_ge_atTop (1:ℝ),
      (codegreeScale_atTop.const_mul_atTop hGap).eventually_gt_atTop (1:ℝ)] with n hn hg
    have hpos : 0 < codegreeScale n := zero_lt_one.trans_le hn
    apply (prob_mono_on (D n) _ (fun r => !L n r || H n r) ?_).trans (finite_prob_or_bound (D n) _ _)
    intro r _ hBad
    by_contra hBoth
    have hL' : tipCount cL n ≤ X n r := by
      by_contra hh
      apply hBoth
      simp [L,hh]
    have hH' : X n r < tipCount cH n := by
      apply Nat.lt_of_not_ge
      intro hh
      apply hBoth
      simp [H,hh]
    have hLo : cL*codegreeScale n < (X n r:ℝ)+1 := by
      have hf := Nat.lt_floor_add_one (cL*codegreeScale n)
      change cL*codegreeScale n < (tipCount cL n:ℝ)+1 at hf
      exact hf.trans_le (add_le_add_left (by exact_mod_cast hL') _)
    have hHi : (X n r:ℝ) < cH*codegreeScale n := by
      have hh : (X n r:ℝ) < (tipCount cH n:ℝ) := by exact_mod_cast hH'
      exact hh.trans_le (Nat.floor_le (mul_nonneg hcH.le hpos.le))
    have hBot : 2-ε < (X n r:ℝ)/codegreeScale n := by
      apply (lt_div_iff₀ hpos).mpr
      change (1:ℝ) < (cL-(2-ε))*codegreeScale n at hg
      linarith only [hLo,hg]
    have hTop : (X n r:ℝ)/codegreeScale n < 2+ε := by
      exact ((div_lt_iff₀ hpos).mpr hHi).trans (by unfold cH; linarith)
    have hAbs : |(X n r:ℝ)/codegreeScale n-2| < ε :=
      abs_lt.mpr ⟨by linarith only [hBot],by linarith only [hTop]⟩
    exact (not_le_of_gt hAbs) (of_decide_eq_true hBad)

end
end JSP960.BookJointSurvival.Timeline

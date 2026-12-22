module

-- Source-only: a positive all-length envelope for the actual trimmed covariance.
public import TrueFourCycleAdjacentOpenCovarianceTrim
public import TrueFourCycleEffectiveSharedSpokeDeadline
public import TrueFourCycleEffectiveSharedSpokeConditionalIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Filter Finset Set JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

def adjacentOpenPositiveProbeMass {L : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) : ℝ :=
  let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
  let J (k l : Fin (L+1)) := (P (EffectiveJointProbeEvent k.val l.val t s)).toReal
  let R (k l : Fin (L+1)) := (P (EffectiveLeftProbeEvent k.val t)).toReal *
    (P (EffectiveRightProbeEvent l.val s)).toReal
  ∑ k : Fin (L+1),∑ l : Fin (L+1),
    ((if k.val+l.val=L ∨ k.val+l.val=L+1 then J k l else 0) +
      (if L+1≤k.val+l.val then R k l else 0))

private theorem adjacent_meeting_covariance_nonneg {L k l : ℕ} (h : k+l=L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)]
    (t s : ℝ) :
    let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
    0≤(P (EffectiveJointProbeEvent k l t s)).toReal-
      (P (EffectiveLeftProbeEvent k t)).toReal*(P (EffectiveRightProbeEvent l s)).toReal := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  dsimp only
  have hEq := effective_probe_one_spoke_covariance h t s (fun _=>clockMeasure) ν
  dsimp only at hEq
  rw [hEq]
  apply integral_nonneg
  intro z
  have hK := effective_vertex_meeting_kernel_explicit h ν z t s
  dsimp only at hK
  rw [hK]
  split
  · refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr ?_))
      (Finset.prod_nonneg (fun _ _=>ENNReal.toReal_nonneg))
    exact (effective_lifetime_tail_bounds _ _).2
  · exact le_rfl

set_option maxHeartbeats 2500000 in
/-- No hypothesis of the form L ε = o(1) here. The factor
`(1+ε)^(2(2L+1))` is an exact per-coordinate majorization; put it
into the positive normalized letter rate before taking a long tail. -/
theorem adjacent_open_packed_covariance_positive_all_lengths {L : ℕ}
    (μ ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]
    {t s ε : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1) (hε : 0≤ε)
    (hRel : ∀ i a,a∈Icc (0:ℝ) 1→
      |offLifetimeTail (μ i) a-offLifetimeTail (ν i) a|≤ε*offLifetimeTail (ν i) a) :
    |adjacentOpenPathCovariance μ t s|≤
      ((1+ε)^Fintype.card (EffectivePathLifeKey L))^2*adjacentOpenPositiveProbeMass ν t s := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let clocks : Fin L→Measure ℝ := fun _=>clockMeasure
  let x := (1+ε)^Fintype.card (EffectivePathLifeKey L)
  have hx : 1≤x := one_le_pow₀ (by linarith only [hε])
  have hxx : x≤x^2 := by nlinarith only [hx,mul_nonneg (show 0≤x by linarith) (sub_nonneg.mpr hx)]
  let J (ξ : EffectivePathLifeKey L→Measure ℝ) (k l : Fin (L+1)) :=
    (((Measure.pi clocks).prod (Measure.pi ξ)) (EffectiveJointProbeEvent k.val l.val t s)).toReal
  let R (ξ : EffectivePathLifeKey L→Measure ℝ) (k l : Fin (L+1)) :=
    (((Measure.pi clocks).prod (Measure.pi ξ)) (EffectiveLeftProbeEvent k.val t)).toReal *
      (((Measure.pi clocks).prod (Measure.pi ξ)) (EffectiveRightProbeEvent l.val s)).toReal
  have hJB (k l : Fin (L+1)) : J μ k l≤x^2*J ν k l := by
    have H : |J μ k l-J ν k l|≤(x-1)*J ν k l :=
      adjacent_open_joint_probe_relative μ ν k.val l.val hs ht hε hRel
    exact (show J μ k l≤x*J ν k l by linarith only [(abs_le.mp H).2]).trans
      (mul_le_mul_of_nonneg_right hxx ENNReal.toReal_nonneg)
  have hRB (k l : Fin (L+1)) : R μ k l≤x^2*R ν k l := by
    have H : |R μ k l-R ν k l|≤(x^2-1)*R ν k l :=
      adjacent_open_duplicate_probe_product_relative μ ν k.val l.val ht hs hε hRel
    linarith only [(abs_le.mp H).2]
  let F (k l : Fin (L+1)) := if k.val+l.val=L then (-1:ℝ)^L*(J μ k l-R μ k l) else 0
  let G (k l : Fin (L+1)) := if k.val+l.val=L+1 then (-1:ℝ)^(L+1)*J μ k l else 0
  let H (k l : Fin (L+1)) := if L+1≤k.val+l.val then (-1:ℝ)^(k.val+l.val)*R μ k l else 0
  let M (k l : Fin (L+1)) :=
    (if k.val+l.val=L ∨ k.val+l.val=L+1 then J ν k l else 0) +
    (if L+1≤k.val+l.val then R ν k l else 0)
  have hNeg (j : ℕ) : |(-1:ℝ)^j|=1 := by rw [abs_pow]; norm_num
  have hPt (k l : Fin (L+1)) : |F k l+G k l-H k l|≤x^2*M k l := by
    by_cases h0 : k.val+l.val=L
    · have h1 : k.val+l.val≠L+1 := by omega
      have h2 : ¬L+1≤k.val+l.val := by omega
      have hμ : 0≤J μ k l-R μ k l := adjacent_meeting_covariance_nonneg h0 μ t s
      simp only [F,G,H,M,ite_eq_left h0,ite_eq_right h1,ite_eq_right h2,ite_eq_left (show k.val+l.val=L ∨ k.val+l.val=L+1 from Or.inl h0),add_zero,sub_zero,
        abs_mul,hNeg,one_mul,abs_of_nonneg hμ]
      exact (sub_le_self _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).trans (hJB k l)
    · by_cases h1 : k.val+l.val=L+1
      · have h2 : L+1≤k.val+l.val := by omega
        simp only [F,G,H,M,ite_eq_right h0,ite_eq_left h1,ite_eq_left h2,ite_eq_left (show k.val+l.val=L ∨ k.val+l.val=L+1 from Or.inr h1),zero_add]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul,abs_mul,hNeg,hNeg,one_mul,one_mul,
          abs_of_nonneg (show 0≤J μ k l from ENNReal.toReal_nonneg),
          abs_of_nonneg (show 0≤R μ k l from mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
          mul_add]
        exact add_le_add (hJB k l) (hRB k l)
      · by_cases h2 : L+1≤k.val+l.val
        · simp only [F,G,H,M,ite_eq_right h0,ite_eq_right h1,ite_eq_right (not_or.mpr ⟨h0,h1⟩),ite_eq_left h2,
            zero_add,zero_sub,abs_neg,abs_mul,hNeg,one_mul,
            abs_of_nonneg (show 0≤R μ k l from mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
          exact hRB k l
        · simp [F,G,H,M,h0,h1,show ¬L<k.val+l.val from h2]
  have hCov : adjacentOpenPathCovariance μ t s=(∑ k,∑ l,F k l)+(∑ k,∑ l,G k l)-(∑ k,∑ l,H k l) :=
    effective_path_covariance_sector_sum t s clocks μ
  rw [hCov,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  have hSum : (∑ k,((∑ l,F k l)+(∑ l,G k l)-(∑ l,H k l))) = ∑ k,∑ l,(F k l+G k l-H k l) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hSum]
  change |(∑ k,∑ l,(F k l+G k l-H k l))|≤x^2*(∑ k,∑ l,M k l)
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _=>?_))
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l _=>hPt k l))

#print axioms adjacent_open_packed_covariance_positive_all_lengths
end
end JSP960.TrueFourCycle

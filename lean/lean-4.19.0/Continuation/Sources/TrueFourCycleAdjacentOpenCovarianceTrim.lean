module

-- Source-only: sum exactly the three relative trim bills of the literal packed covariance.
public import TrueFourCycleAdjacentOpenDuplicateTrim
public import TrueFourCycleEffectiveSignedResourceProxyPathSpokeIntegralRebase
public import TrueFourCycleEffectiveCovarianceSectors
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Filter Finset Set JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

def adjacentOpenPathCovariance {L : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) : ℝ :=
  let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
  (∫ x,effectivePathLeftRead t x*effectivePathRightRead s x ∂P) -
    (∫ x,effectivePathLeftRead t x ∂P)*(∫ x,effectivePathRightRead s x ∂P)

def adjacentOpenTrimBill {L : ℕ} (ν : EffectivePathLifeKey L→Measure ℝ) (t s ε : ℝ) : ℝ :=
  let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
  let M := Fintype.card (EffectivePathLifeKey L)
  let J (k l : Fin (L+1)) := (P (EffectiveJointProbeEvent k.val l.val t s)).toReal
  let R (k l : Fin (L+1)) := (P (EffectiveLeftProbeEvent k.val t)).toReal *
    (P (EffectiveRightProbeEvent l.val s)).toReal
  (∑ k : Fin (L+1),∑ l : Fin (L+1),
    if k.val+l.val=L then (2*((M-1:ℕ):ℝ)*ε*(1+ε)+2*ε)*J k l else 0) +
  (∑ k : Fin (L+1),∑ l : Fin (L+1),
    if k.val+l.val=L+1 then ((1+ε)^M-1)*J k l else 0) +
  (∑ k : Fin (L+1),∑ l : Fin (L+1),
    if L+1≤k.val+l.val then (((1+ε)^M)^2-1)*R k l else 0)

set_option maxHeartbeats 2200000 in
/-- The common-field signed covariance is retained. Only the difference
is bounded by the exact positive joint/independent probes. The smallness
of the *total* number of replaced factors is used here; the long
positive tail is handled before applying this theorem. -/
theorem adjacent_open_packed_covariance_trim_short {L : ℕ}
    (μ ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i,IsProbabilityMeasure (μ i)] [∀ i,IsProbabilityMeasure (ν i)]
    {t s ε : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (hs : s∈Set.Icc (0:ℝ) 1) (hε : 0≤ε)
    (hSmall : (1+ε)^(Fintype.card (EffectivePathLifeKey L)-1)≤2)
    (hRel : ∀ i a,a∈Set.Icc (0:ℝ) 1→
      |offLifetimeTail (μ i) a-offLifetimeTail (ν i) a|≤ε*offLifetimeTail (ν i) a) :
    |adjacentOpenPathCovariance μ t s-adjacentOpenPathCovariance ν t s|≤
      adjacentOpenTrimBill ν t s ε := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let clocks : Fin L→Measure ℝ := fun _=>clockMeasure
  let M := Fintype.card (EffectivePathLifeKey L)
  let J (ξ : EffectivePathLifeKey L→Measure ℝ) (k l : Fin (L+1)) :=
    (((Measure.pi clocks).prod (Measure.pi ξ)) (EffectiveJointProbeEvent k.val l.val t s)).toReal
  let R (ξ : EffectivePathLifeKey L→Measure ℝ) (k l : Fin (L+1)) :=
    (((Measure.pi clocks).prod (Measure.pi ξ)) (EffectiveLeftProbeEvent k.val t)).toReal *
      (((Measure.pi clocks).prod (Measure.pi ξ)) (EffectiveRightProbeEvent l.val s)).toReal
  let F ξ (k l : Fin (L+1)) := if k.val+l.val=L then (-1:ℝ)^L*(J ξ k l-R ξ k l) else 0
  let G ξ (k l : Fin (L+1)) := if k.val+l.val=L+1 then (-1:ℝ)^(L+1)*J ξ k l else 0
  let H ξ (k l : Fin (L+1)) := if L+1≤k.val+l.val then (-1:ℝ)^(k.val+l.val)*R ξ k l else 0
  let A (k l : Fin (L+1)) := if k.val+l.val=L then
    (2*((M-1:ℕ):ℝ)*ε*(1+ε)+2*ε)*J ν k l else 0
  let B (k l : Fin (L+1)) := if k.val+l.val=L+1 then ((1+ε)^M-1)*J ν k l else 0
  let C (k l : Fin (L+1)) := if L+1≤k.val+l.val then (((1+ε)^M)^2-1)*R ν k l else 0
  have hNeg (j : ℕ) : |(-1:ℝ)^j|=1 := by
    rw [abs_pow]
    norm_num
  have hMark : ∀ᵐ z ∂Measure.pi clocks,∀ j,z j∈Set.Icc (0:ℝ) 1 :=
    (iid_clock_coordinates_unit (I:=Fin L)).mono (fun _ hz j=>Ioc_subset_Icc_self (hz j))
  have hF (k l : Fin (L+1)) : |F μ k l-F ν k l|≤A k l := by
    by_cases hx : k.val+l.val=L
    · have hS := effective_proxy_integrated_spoke_relative_to_joint hx clocks hMark μ ν ht hs hε hRel
      dsimp only at hS
      simp only [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ] at hS
      have hx' := hS hSmall
      have hμ : J μ k l-R μ k l=∫ x,effectiveVertexMeetingMarkKernel hx μ t s x ∂Measure.pi clocks :=
        effective_probe_one_spoke_covariance hx t s clocks μ
      have hν : J ν k l-R ν k l=∫ x,effectiveVertexMeetingMarkKernel hx ν t s x ∂Measure.pi clocks :=
        effective_probe_one_spoke_covariance hx t s clocks ν
      change |(if k.val+l.val=L then (-1:ℝ)^L*(J μ k l-R μ k l) else 0) -
        (if k.val+l.val=L then (-1:ℝ)^L*(J ν k l-R ν k l) else 0)|≤_
      rw [ite_eq_left hx,ite_eq_left hx,←mul_sub,abs_mul,hNeg,one_mul,hμ,hν]
      simpa only [A,ite_eq_left hx] using hx'
    · simp [F,A,hx]
  have hG (k l : Fin (L+1)) : |G μ k l-G ν k l|≤B k l := by
    by_cases hx : k.val+l.val=L+1
    · simp only [G,B,ite_eq_left hx,←mul_sub,abs_mul,hNeg,one_mul]
      exact adjacent_open_joint_probe_relative μ ν k.val l.val hs ht hε hRel
    · simp [G,B,hx]
  have hH (k l : Fin (L+1)) : |H μ k l-H ν k l|≤C k l := by
    by_cases hx : L+1≤k.val+l.val
    · simp only [H,C,ite_eq_left hx,←mul_sub,abs_mul,hNeg,one_mul]
      exact adjacent_open_duplicate_probe_product_relative μ ν k.val l.val ht hs hε hRel
    · simp only [H,C,ite_eq_right hx,sub_zero,abs_zero,le_refl]
  have hSum (X Y Z : Fin (L+1)→Fin (L+1)→ℝ) (h : ∀ k l,|X k l-Y k l|≤Z k l) :
      |(∑ k,∑ l,X k l)-(∑ k,∑ l,Y k l)|≤∑ k,∑ l,Z k l := by
    rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _=>?_))
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l _=>h k l))
  have hCovμ : adjacentOpenPathCovariance μ t s =
    (∑ k,∑ l,F μ k l)+(∑ k,∑ l,G μ k l)-(∑ k,∑ l,H μ k l) :=
    effective_path_covariance_sector_sum t s clocks μ
  have hCovν : adjacentOpenPathCovariance ν t s =
    (∑ k,∑ l,F ν k l)+(∑ k,∑ l,G ν k l)-(∑ k,∑ l,H ν k l) :=
    effective_path_covariance_sector_sum t s clocks ν
  rw [hCovμ,hCovν]
  have hReorder :
    ((∑ k,∑ l,F μ k l)+(∑ k,∑ l,G μ k l)-(∑ k,∑ l,H μ k l)) -
    ((∑ k,∑ l,F ν k l)+(∑ k,∑ l,G ν k l)-(∑ k,∑ l,H ν k l)) =
    (((∑ k,∑ l,F μ k l)-(∑ k,∑ l,F ν k l))+
      ((∑ k,∑ l,G μ k l)-(∑ k,∑ l,G ν k l)))-
      ((∑ k,∑ l,H μ k l)-(∑ k,∑ l,H ν k l)) := by ring
  rw [hReorder]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (hSum _ _ _ hF) (hSum _ _ _ hG))) (hSum _ _ _ hH))

#print axioms adjacent_open_packed_covariance_trim_short
end
end JSP960.TrueFourCycle

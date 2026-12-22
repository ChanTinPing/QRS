module

public import TrueFourCycleEffectiveSignedResourceProxyPathMissingRimProbes
public import TrueFourCycleEffectiveSignedResourceProxyPathFullProbeRebase
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open scoped Classical BigOperators
noncomputable section

private theorem rim_spoke_split {L : ℕ} (k : Fin (L+1)) :
    k.val + (L-k.val) = L :=
  Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)

/-- Unrestricted word extension does not change the covariance:
when a link is absent, one of its calls must be in each non-disjoint
probe sector. This includes the independent duplicated product
and both empty-arm spoke cuts. -/
theorem effective_proxy_missing_rim_covariance_zero
    {L : ℕ} (μ : Fin L→Measure ℝ) [∀ p,IsProbabilityMeasure (μ p)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ r,IsProbabilityMeasure (ν r)]
    (j : Fin L) (hν : ∀ x≥0,offLifetimeTail (ν (.inr j)) x=0)
    (hμ : ∀ᵐ m ∂Measure.pi μ,0 ≤ m j) (t s : ℝ) :
    effectiveProxyPathCovariance μ ν t s=0 := by
  classical
  unfold effectiveProxyPathCovariance
  rw [effective_proxy_path_covariance_packed]
  let P := (Measure.pi μ).prod (Measure.pi ν)
  have hProd (k l : ℕ) (hl : L≤k+l) :
      (P (EffectiveLeftProbeEvent k t)).toReal *
        (P (EffectiveRightProbeEvent l s)).toReal=0 := by
    have hp := effective_proxy_missing_rim_probe_probabilities (k:=k) (l:=l)
      μ ν j hν hμ t s
    by_cases hk : j.val<k
    · rw [hp.1 hk,zero_mul]
    · have hJ := j.isLt
      have hR := Fin.val_rev j
      have hr : j.rev.val<l := by omega
      rw [hp.2.1 hr,mul_zero]
  have hJoint (k l : ℕ) (hl : L≤k+l) :
      (P (EffectiveJointProbeEvent k l t s)).toReal=0 :=
    (effective_proxy_missing_rim_probe_probabilities (k:=k) (l:=l) μ ν j hν hμ t s).2.2 hl
  have hShared (k : Fin L) :
      (P (EffectiveJointProbeEvent (k.val+1) (k.rev.val+1) t s)).toReal=0 := by
    apply hJoint
    have hk := k.isLt
    have hr := Fin.val_rev k
    omega
  have hSpoke (k : Fin (L+1)) :
      (∫ x,effectiveVertexMeetingMarkKernel (rim_spoke_split k)
        ν t s x ∂Measure.pi μ)=0 := by
    rw [←effective_probe_one_spoke_covariance (rim_spoke_split k)
      t s μ ν]
    have hk : L≤k.val+(L-k.val) := (rim_spoke_split k).ge
    rw [hJoint _ _ hk,hProd _ _ hk,sub_zero]
  have hOverlap (k l : Fin (L+1)) :
      (if L+1≤k.val+l.val then (-1:ℝ)^(k.val+l.val)*
        ((P (EffectiveLeftProbeEvent k.val t)).toReal*
          (P (EffectiveRightProbeEvent l.val s)).toReal) else 0)=0 := by
    by_cases hh : L+1≤k.val+l.val
    · rw [ite_eq_left hh,hProd _ _ (by omega),mul_zero]
    · rw [ite_eq_right hh]
  change (-1:ℝ)^L*(∑ k,_) + (-1:ℝ)^(L+1)*(∑ k,_) -
    (∑ k : Fin (L+1),∑ l : Fin (L+1),_) = 0
  dsimp only [P] at hSpoke hShared hOverlap
  simp only [hSpoke,hShared,hOverlap,sum_const_zero,mul_zero,add_zero,sub_zero]

#print axioms effective_proxy_missing_rim_covariance_zero
end
end JSP960.TrueFourCycle

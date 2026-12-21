module

public import TrueFourCycleEffectiveSignedResourceProxyPathFixedShortEqualScalar
public import TrueFourCycleEffectiveSignedResourceProxyPathTrimPositiveBoundaryPhaseAmplitude
public import TrueFourCycleEffectiveSignedResourceProxyPathTrimPositiveSpokeAmplitude
public import TrueFourCycleEffectiveSignedResourceProxyPathFullPassiveRebase
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

/-- At a fixed short length, every joint sector retains one Q after
restoring the two endpoints. This sharper estimate is needed only
on the finitely many literal induced short wheels. -/
theorem effective_proxy_fixed_short_equal_word_positive {L : ℕ} (hL : 0<L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {D u κ : ℝ} (hD : 1≤D) (hu : u∈Icc 0 (degreeGateNormHorizon D))
    (hκ : 1≤κ) (hκL : κ^(2*L+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D u∈Icc (0:ℝ) 1)
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let μ := fun _ : Fin L=>clockMeasure
    let t := effectiveLinkPhysicalTime D u
    effectiveProxyPositiveMainBill μ ν t t+effectiveProxyIndepOverlapBill μ ν t t≤
      (2*(2*(L:ℝ)+1)*u^L+8)*Real.exp (-u)*(D⁻¹)^L := by
  intro μ t
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hD₀ : 0<D := by linarith
  have hu₀ := hu.1
  let H := 2*Real.exp (-u)*u^L*(D⁻¹)^L
  have hFac (p : ℕ) : u^p/(p.factorial:ℝ)≤u^p :=
    div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos p)
  have hFact (p q : ℕ) :
      effectiveFactorialLengthWeight u u (p,q)≤u^(p+q) := by
    unfold effectiveFactorialLengthWeight
    rw [pow_add]
    exact mul_le_mul (hFac p) (hFac q) (by positivity) (by positivity)
  have hP (k : Fin (L+1)) :
      effectiveProxyProbeProbability μ ν k.val (L-k.val) t t≤H := by
    by_cases h0 : k.val=0
    · obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
      have A := (effective_proxy_trim_positive_boundary_word_phase_amplitudes ν
        hD₀ hu₀ hu₀ hκ hκL ht ht hQ).2
      have B := (effective_proxy_fixed_short_boundary_phase p hu₀).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hFac p) (Real.exp_nonneg _)) hu₀)
      have C := A.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left B (by positivity)) (by positivity))
      simpa only [H,h0,Nat.sub_zero,show u*(Real.exp u*u^p)=Real.exp u*u^(p+1) by rw [pow_succ];ring,
        effective_proxy_fixed_short_equal_phase_scale] using C
    · by_cases h1 : k.val=L
      · obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L≠0)
        have A := (effective_proxy_trim_positive_boundary_word_phase_amplitudes ν
          hD₀ hu₀ hu₀ hκ hκL ht ht hQ).1
        have B := (effective_proxy_fixed_short_boundary_phase p hu₀).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hFac p) (Real.exp_nonneg _)) hu₀)
        have C := A.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left B (by positivity)) (by positivity))
        simpa only [H,h1,Nat.sub_self,show u*(Real.exp u*u^p)=Real.exp u*u^(p+1) by rw [pow_succ];ring,
          effective_proxy_fixed_short_equal_phase_scale] using C
      · let p := k.val-1
        let q := L-k.val-1
        have hk : k.val≤L := Nat.le_of_lt_succ k.isLt
        have ha : p+1=k.val := by dsimp [p]; omega
        have hb : q+1=L-k.val := by dsimp [q]; omega
        have he : p+1+(q+1)=L := by rw [ha,hb];omega
        have A := effective_proxy_trim_positive_spoke_word_amplitude he ν hD₀ hu₀ hu₀ hκ hκL ht ht hQ
        have B := (effective_proxy_fixed_short_spoke_phase p q hu₀ hu₀).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hFact p q) (Real.exp_nonneg _))
            (mul_nonneg hu₀ hu₀))
        have C := A.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left B (by positivity)) (by positivity))
        simpa only [H,ha,hb,min_self,
          show u*u*(Real.exp u*u^(p+q))=Real.exp u*u^L by
            rw [←he]; simp only [pow_add,pow_one];ring,
          effective_proxy_fixed_short_equal_phase_scale] using C
  have hF (k : Fin L) :
      effectiveProxyProbeProbability μ ν (k.val+1) (k.rev.val+1) t t≤H := by
    have A := effective_proxy_repeat_face_word_amplitude k ν hD₀ hu₀ hu₀ hκ hκL ht ht hQ
    have B := (effective_proxy_fixed_short_face_phase k.val k.rev.val hu₀ hu₀).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hFact k.val k.rev.val) (Real.exp_nonneg _))
        (le_min hu₀ hu₀))
    have C := A.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left B (by positivity)) (by positivity))
    have hLen : k.val+k.rev.val+1=L := by rw [Fin.val_rev];have := k.isLt;omega
    simpa only [H,min_self,show u*(Real.exp u*u^(k.val+k.rev.val))=Real.exp u*u^L by
      rw [←congrArg (fun n : ℕ => u^n) hLen, pow_succ]; ring,effective_proxy_fixed_short_equal_phase_scale] using C
  have hMain : effectiveProxyPositiveMainBill μ ν t t≤((L+1:ℕ):ℝ)*H+(L:ℝ)*H := by
    unfold effectiveProxyPositiveMainBill
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      add_le_add (sum_le_sum (s:=Finset.univ) fun k _=>hP k) (sum_le_sum (s:=Finset.univ) fun k _=>hF k)
  have hI : effectiveProxyIndepOverlapBill μ ν t t≤8*Real.exp (-u)*(D⁻¹)^L := by
    refine (effective_proxy_independent_uniform_word ν hD hu₀ hu₀ hκ hκL ht ht hQ).trans ?_
    rw [pow_succ, ←mul_assoc]
    exact (mul_le_mul_of_nonneg_left (effective_proxy_independent_word_inverse_absorbs_endpoint hD hu)
      (show 0≤4*(D⁻¹)^L by positivity)).trans_eq (by ring)
  exact (add_le_add hMain hI).trans_eq (by unfold H; push_cast;ring)

theorem effective_proxy_fixed_short_equal_word {L : ℕ} (hL : 0<L)
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)]
    {D u κ : ℝ} (hD : 1≤D) (hu : u∈Icc 0 (degreeGateNormHorizon D))
    (hκ : 1≤κ) (hκL : κ^(2*L+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D u∈Icc (0:ℝ) 1)
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (ν e) t≤κ*effectiveProxySafeProfile D t) :
    let μ := fun _ : Fin L=>clockMeasure
    let t := effectiveLinkPhysicalTime D u
    |effectiveProxyPathCovariance μ ν t t|≤
      (2*(2*(L:ℝ)+1)*u^L+8)*Real.exp (-u)*(D⁻¹)^L := by
  intro μ t
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  exact (effective_proxy_full_covariance_abs μ ν t t).trans
    (effective_proxy_fixed_short_equal_word_positive hL ν hD hu hκ hκL ht hQ)

#print axioms effective_proxy_fixed_short_equal_word_positive
#print axioms effective_proxy_fixed_short_equal_word
end
end JSP960.TrueFourCycle

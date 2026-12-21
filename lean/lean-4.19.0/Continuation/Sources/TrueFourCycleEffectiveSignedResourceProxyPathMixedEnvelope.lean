module

public import TrueFourCycleEffectiveSignedResourceProxyTetraMixedPhaseIntegral
public import TrueFourCycleEffectiveSignedResourceProxyGlobalInputs
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory intervalIntegral JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators Interval Classical
noncomputable section

/-- A whole-roster active bill N·D·Q(s) and the separate neutral
bill N·D (already restored to physical units) suffice for (6).
The neutral term gets the literal multiplier 2Q(t), and
Q(t)≤Q(s) on the physical triangle s≤t. No cancellation in (6). -/
theorem effective_proxy_physical_mixed_from_roster
    (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    {D u A B : ℝ} (hD : 0<D) (hu : 0≤u) (hA : 0≤A) (hB : 0≤B)
    (Ψ : ℝ→ℝ→CutEdge g→CutFace T→ℝ) (C : ℝ→CutEdge g→CutFace T→ℝ)
    (hψ : ∀ e q,Continuous (fun s=>Ψ (effectiveLinkPhysicalTime D u) s e q))
    (hc : ∀ e q,Continuous (fun s=>C s e q))
    (hActive : ∀ s∈Icc (0:ℝ) (effectiveLinkPhysicalTime D u),
      (∑ q : CutFace T,∑ e∈physicalFace g T hw q,
        |Ψ (effectiveLinkPhysicalTime D u) s e q|)≤A*D*effectiveProxySafeProfile D s)
    (hNeutral : ∀ s∈Icc (0:ℝ) (effectiveLinkPhysicalTime D u),
      (∑ q : CutFace T,∑ e∈physicalFace g T hw q,|C s e q|)≤B*D) :
    let t := effectiveLinkPhysicalTime D u
    (∑ q : CutFace T,∑ e∈physicalFace g T hw q,
      ((∫ s in (0:ℝ)..t,|Ψ t s e q|+2*Real.exp (-u)*|C s e q|)/Real.exp (-u)))/D
      ≤(A+2*B)*Real.exp (2*u)/D := by
  intro t
  let R := fun s=>∑ q : CutFace T,∑ e∈physicalFace g T hw q,
    (|Ψ t s e q|+2*Real.exp (-u)*|C s e q|)
  have hR : Continuous R := by
    unfold R
    exact continuous_finset_sum _ fun q _=>continuous_finset_sum _ fun e _=>
      (hψ e q).abs.add (continuous_const.mul (hc e q).abs)
  have hQt : effectiveProxySafeProfile D t=Real.exp (-u) :=
    effective_proxy_safe_profile_phase hD hu
  have hQ (s : ℝ) (hs : s∈Icc (0:ℝ) t) :
      Real.exp (-u)≤effectiveProxySafeProfile D s := by
    rw [←hQt]
    unfold effectiveProxySafeProfile effectiveLinkPhysicalProfile
    have H : (1+2*D*max (0:ℝ) s)≤1+2*D*max (0:ℝ) t := by
      gcongr
      exact hs.2
    exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt H)
  have hBo (s : ℝ) (hs : s∈Icc (0:ℝ) t) :
      R s≤(A+2*B)*D*effectiveProxySafeProfile D s := by
    unfold R
    simp_rw [sum_add_distrib,←mul_sum]
    have H := add_le_add (hActive s hs)
      (mul_le_mul_of_nonneg_left (hNeutral s hs) (by positivity : 0≤2*Real.exp (-u)))
    exact H.trans (by
      have Hq := mul_le_mul_of_nonneg_left (hQ s hs) (by positivity : 0≤2*B*D)
      nlinarith only [Hq])
  have hG := effective_proxy_tetra_global_mixed_integral hD hu
    (show 0≤(A+2*B)/2304 by positivity) R hR (fun s hs=>
      (hBo s hs).trans_eq (by ring))
  have hEx : (∑ q : CutFace T,∑ e∈physicalFace g T hw q,
      ((∫ s in (0:ℝ)..t,|Ψ t s e q|+2*Real.exp (-u)*|C s e q|)/Real.exp (-u)))/D
      = (∫ s in (0:ℝ)..t,R s)/(D*Real.exp (-u)) := by
    have hInt (q : CutFace T) (e : CutEdge g) :
        IntervalIntegrable (fun s=>|Ψ t s e q|+2*Real.exp (-u)*|C s e q|) volume 0 t :=
      ((hψ e q).abs.add (continuous_const.mul (hc e q).abs)).intervalIntegrable _ _
    have hEq : (∫ s in (0:ℝ)..t,R s)=∑ q : CutFace T,∑ e∈physicalFace g T hw q,
        ∫ s in (0:ℝ)..t,|Ψ t s e q|+2*Real.exp (-u)*|C s e q| := by
      unfold R
      have hRow (q : CutFace T) :
          IntervalIntegrable (fun s=>∑ e∈physicalFace g T hw q,
            (|Ψ t s e q|+2*Real.exp (-u)*|C s e q|)) volume 0 t := by
        exact (continuous_finset_sum (physicalFace g T hw q) fun e _=>
          (hψ e q).abs.add (continuous_const.mul (hc e q).abs)).intervalIntegrable _ _
      rw [intervalIntegral.integral_finset_sum (s:=Finset.univ) (fun q _=>hRow q)]
      apply sum_congr rfl
      intro q _
      exact intervalIntegral.integral_finset_sum (fun e _=>hInt q e)
    rw [hEq]
    simp_rw [←Finset.sum_div]
    ring
  rw [hEx]
  exact hG.trans_eq (by ring)

#print axioms effective_proxy_physical_mixed_from_roster
end
end JSP960.TrueFourCycle

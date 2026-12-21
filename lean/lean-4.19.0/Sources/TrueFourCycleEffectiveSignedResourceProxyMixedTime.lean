module

public import TrueFourCycleEffectiveDysonJointClock
public import TrueFourCycleEffectiveSignedResourceProxyConstruct
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

def effectiveProxyMixedSource {I T : Type*} (Ψ : ℝ→ℝ→I→T→ℝ) (t : ℝ) (e : I) (q : T) : ℝ :=
  ∫ s in (0:ℝ)..t, Ψ t s e q

def effectiveProxyNeutralSource {I T : Type*} (C : ℝ→I→T→ℝ) (t : ℝ) (e : I) (q : T) : ℝ :=
  ∫ s in (0:ℝ)..t, C s e q

theorem effective_proxy_mixed_source_continuous {I T : Type*} (Ψ : ℝ→ℝ→I→T→ℝ)
    (e : I) (q : T)
    (h : Continuous (fun p : ℝ×ℝ=>Ψ p.1 p.2 e q)) :
    Continuous (fun t=>effectiveProxyMixedSource Ψ t e q) := by
  have H := effective_clock_interval_joint_continuous (fun t s=>Ψ t s e q) h
  have L := H.comp (continuous_id.prodMk (continuous_const (y:=(0:ℝ))))
  have F (t : ℝ) : effectiveProxyMixedSource Ψ t e q=-(∫ s in t..(0:ℝ),Ψ t s e q) := by
    unfold effectiveProxyMixedSource
    exact integral_symm (μ:=volume) (f:=fun s=>Ψ t s e q) t 0
  simp_rw [F]
  exact L.neg

theorem effective_proxy_neutral_source_bound {I T : Type*} (C : ℝ→I→T→ℝ)
    (e : I) (q : T) {B t : ℝ} (ht : t∈Icc (0:ℝ) 1)
    (hc : ContinuousOn (fun s=>C s e q) (Icc 0 1))
    (h : ∀ s∈Icc (0:ℝ) 1,|C s e q|≤B) :
    |effectiveProxyNeutralSource C t e q|≤t*B := by
  have hS : Icc (0:ℝ) t⊆Icc 0 1 := fun s hs=>⟨hs.1,hs.2.trans ht.2⟩
  have hi : IntervalIntegrable (fun s=>C s e q) volume 0 t := (hc.mono hS).intervalIntegrable_of_Icc ht.1
  refine (abs_integral_le_integral_abs ht.1).trans ?_
  have Bint : IntervalIntegrable (fun _ : ℝ=>B) volume 0 t := intervalIntegrable_const
  exact (integral_mono_on ht.1 hi.abs Bint (fun s hs=>h s (hS hs))).trans_eq (by
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul])

#print axioms effective_proxy_mixed_source_continuous
#print axioms effective_proxy_neutral_source_bound
end
end JSP960.TrueFourCycle

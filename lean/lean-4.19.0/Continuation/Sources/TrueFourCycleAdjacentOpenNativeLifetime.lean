module

-- Source-only: exact probability laws for the same unbanned limiting physical field.
public import TrueFourCycleAdjacentOpenCommonLifetime
public import TrueFourCycleEffectiveSignedResourceProxyNativeWindow
public import TrueFourCycleEffectiveRelativeCoreFields
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set MeasureTheory JSP960.BookPrivateCavity
open scoped Topology BigOperators Classical
noncomputable section
variable {E T : Type*} [DecidableEq T]

theorem adjacent_private_survive_antitone_unit (Γ : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) {D : ℝ} (hD : 0<D) (h : EffectiveProxyPrivateData Γ hit D) (e : E) :
    AntitoneOn (Γ.survive hit e) (Icc 0 1) := by
  have hHit (q : T) : MonotoneOn (hit e q) (Icc 0 1) := by
    let derivAt (t : ℝ) := Γ.omit hit (Γ.left e q) q t*Γ.omit hit (Γ.right e q) q t
    have H (t : ℝ) (ht : t∈Ioo 0 1) : HasDerivAt (hit e q) (derivAt t) t :=
      paired_hit_hasDerivAt_local Γ hit h.hitCont e q t (pairedOnUnit.eventually_eq h.paired e q ht)
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (h.hitCont e q).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (H t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(H t ht).deriv]
      obtain ⟨u,hu,rfl⟩ := effective_proxy_phase_surj hD
        (show t∈Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2.le⟩)
      exact mul_nonneg ((h.bounds u hu (Γ.left e q)).2.2 q).2.2.1.le
        ((h.bounds u hu (Γ.right e q)).2.2 q).2.2.1.le
  intro s hs t ht hst
  unfold Catalog.survive
  apply Finset.prod_le_prod₀
  · intro q hq
    obtain ⟨u,hu,rfl⟩ := effective_proxy_phase_surj hD ht
    have hCap := ((h.bounds u hu e).2.2 q).2.1
    rw [effectiveProxyPrivateHistory,ite_eq_left hq] at hCap
    linarith
  · exact fun q _=>sub_le_sub_left (hHit q hs ht hst) _

/-- The output measures realize precisely the same profile used by the
private Duhamel and transfer modules; the field is not recentered or
chosen anew at each position. Their tails are globally continuous so
the finite ordered probe integrals apply without a new cut theorem. -/
theorem adjacent_private_limit_lifetime_family (Γ : Catalog (E:=E) (T:=T))
    (hit : E→T→ℝ→ℝ) {D : ℝ} (hD : 0<D) (h : EffectiveProxyPrivateData Γ hit D) :
    ∃ law : E→Measure ℝ, (∀ e,IsProbabilityMeasure (law e)) ∧
      (∀ e,Continuous (offLifetimeTail (law e))) ∧
      ∀ e t,t∈Icc 0 1 → offLifetimeTail (law e) t=Γ.survive hit e t := by
  have hL (e : E) : ∃ μ : Measure ℝ,IsProbabilityMeasure μ ∧
      Continuous (offLifetimeTail μ) ∧ ∀ t∈Icc 0 1,offLifetimeTail μ t=Γ.survive hit e t := by
    apply adjacent_physical_survival_has_continuous_lifetime (Γ.survive hit e)
      (effective_core_survive_continuous Γ hit h.hitCont e)
      (adjacent_private_survive_antitone_unit Γ hit hD h e)
    · intro t ht
      exact ((effective_proxy_private_physical_bounds Γ hit hD h t ht e).1).le
    · exact congrFun (effective_proxy_private_root_zero Γ hit h.paired) e
  choose law hLaw hCont hSame using hL
  exact ⟨law,hLaw,hCont,hSame⟩

#print axioms adjacent_private_limit_lifetime_family
end
end JSP960.TrueFourCycle

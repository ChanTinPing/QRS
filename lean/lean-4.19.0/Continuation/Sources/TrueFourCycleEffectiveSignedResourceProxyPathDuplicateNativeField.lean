module

public import TrueFourCycleEffectiveSignedPrefixLocalField
public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateEndpointEntry
public import TrueFourCycleEffectiveSignedResourceProxyPathOneClockMatrixPhase
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_proxy_duplicate_product_field_congr {k : ℕ}
    (W R : ℝ→Matrix I I ℝ) (a b : Fin k→ℝ)
    (ha : ∀ i,W (a i)=R (a i)) (hb : ∀ i,W (b i)=R (b i)) :
    effectiveDuplicatePathProduct W W k a b=effectiveDuplicatePathProduct R R k a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [effectiveDuplicatePathProduct,ha 0,hb 0]
    rw [ih (fun i=>a i.succ) (fun i=>b i.succ) (fun i=>ha i.succ) (fun i=>hb i.succ)]

/-- Physical measured and native normalized link charts need agree
only on [0,S]; both exterior phases and all duplicated marks remain
inside it. This is equality, not a perturbative trim estimate. -/
theorem effective_proxy_duplicate_native_field_entry
    (W R : ℝ→Matrix I I ℝ) {U V S : ℝ}
    (hU : U∈Icc 0 S) (hV : V∈Icc 0 S)
    (hEq : ∀ z∈Icc 0 S,W z=R z)
    (p k q : ℕ) :
    let μ := (effectiveOrderedPhaseMeasure (k+1) U).prod (effectiveOrderedPhaseMeasure (k+1) V)
    let K (A : ℝ→Matrix I I ℝ) (z : (Fin (k+1)→ℝ)×(Fin (k+1)→ℝ)) :=
      let F := fun s=> -(effectiveMatrixCLM (I:=I) (A s))
      effectiveOperatorMatrix (orderedLinkDyson false (z.1 0) F (fun _=>1) p U) *
        effectiveDuplicatePathProduct A A (k+1) z.1 (fun j=>z.2 j.rev) *
        (effectiveOperatorMatrix (orderedLinkDyson false (z.2 0) F (fun _=>1) q V))ᵀ
    effectiveEntryIntegral μ (K W)=effectiveEntryIntegral μ (K R) := by
  intro μ K
  ext i j
  unfold effectiveEntryIntegral
  apply integral_congr_ae
  have hAE : ∀ᵐ z ∂μ,EffectiveOrderedMarkWindow z.1 (k+1) 0 U ∧
      EffectiveOrderedMarkWindow z.2 (k+1) 0 V := by
    unfold μ effectiveOrderedPhaseMeasure
    rw [Measure.prod_restrict]
    exact ae_restrict_mem
      ((effective_ordered_arm_window_measurable 0 U).prod (effective_ordered_arm_window_measurable 0 V))
  filter_upwards [hAE] with z hz
  have hA (i : Fin (k+1)) : z.1 i∈Icc 0 U :=
    ⟨(hz.1.2 i i.isLt).le,(hz.1.1.1 i i.isLt).le⟩
  have hB (i : Fin (k+1)) : z.2 i∈Icc 0 V :=
    ⟨(hz.2.2 i i.isLt).le,(hz.2.1.1 i i.isLt).le⟩
  have hMid := effective_proxy_duplicate_product_field_congr W R z.1 (fun i=>z.2 i.rev)
    (fun i=>hEq _ ⟨(hA i).1,(hA i).2.trans hU.2⟩)
    (fun i=>hEq _ ⟨(hB i.rev).1,(hB i.rev).2.trans hV.2⟩)
  let F := fun s=> -(effectiveMatrixCLM (I:=I) (W s))
  let G := fun s=> -(effectiveMatrixCLM (I:=I) (R s))
  have hF (x : ℝ) (hx : x∈Icc 0 S) : F x=G x := by unfold F G; rw [hEq x hx]
  have hL := effective_dyson_local_field_congr false F G
    (fun _=>1) (fun _=>1) (z.1 0) U (hA 0).2
    (fun x hx=>hF x ⟨(hA 0).1.trans hx.1,hx.2.trans hU.2⟩) (fun _ _=>rfl) p
  have hR := effective_dyson_local_field_congr false F G
    (fun _=>1) (fun _=>1) (z.2 0) V (hB 0).2
    (fun x hx=>hF x ⟨(hB 0).1.trans hx.1,hx.2.trans hV.2⟩) (fun _ _=>rfl) q
  change (effectiveOperatorMatrix (orderedLinkDyson false (z.1 0) F (fun _=>1) p U) *
      effectiveDuplicatePathProduct W W (k+1) z.1 (fun i=>z.2 i.rev) *
      (effectiveOperatorMatrix (orderedLinkDyson false (z.2 0) F (fun _=>1) q V))ᵀ) i j =
    (effectiveOperatorMatrix (orderedLinkDyson false (z.1 0) G (fun _=>1) p U) *
      effectiveDuplicatePathProduct R R (k+1) z.1 (fun i=>z.2 i.rev) *
      (effectiveOperatorMatrix (orderedLinkDyson false (z.2 0) G (fun _=>1) q V))ᵀ) i j
  rw [hL,hR,hMid]

#print axioms effective_proxy_duplicate_native_field_entry
end
end JSP960.TrueFourCycle

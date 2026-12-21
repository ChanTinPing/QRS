module

public import SATEnergyFixedWindowPayload
@[expose] public section

/-! The physical root entrance can be tested on any Borel set of its
actual public stream. The finer payload does not reveal sibling marks. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest


def vRestricted (s : Bool) (S : Set SignedLiteralStream) (f : LiteralEdgeWorld → ℝ) :=
  (view s ⁻¹' S).indicator f
theorem vRestricted_nonnegative {f : LiteralEdgeWorld → ℝ} {s : Bool} {S : Set SignedLiteralStream}
    (hf : ∀ w, 0 ≤ f w) : ∀ w,0 ≤ vRestricted s S f w := fun w =>
  Set.indicator_nonneg (fun x _ => hf x) w

theorem payload_test {k : ℕ} (P : RootGate) (T : Fin k → Cyl) (s : Bool)
    (S : Set SignedLiteralStream) :
    ∀ᵐ p ∂clauseBareLaw, ∀ᵐ r ∂clauseLegalMeasure p,
      finiteReadMean (clauseLegalMeasure p) (payload p)
        (fun u => vRestricted s S (askV (.openWord k P T) s) (p,u)) (payload p r) ≤
        if view s (p,r) ∈ S then tollV P T s (R r).2 p.1 r.1 else 0 := by
  have ht := ae_all_iff.mpr (fun q => pulse_toll P T s q)
  filter_upwards [payload_split,Measure.ae_ae_of_ae_compProd fibre_split,
    Measure.quasiMeasurePreserving_fst.ae ht] with p hp hf hh
  have hγ := ae_all_iff.mpr hh
  have hH : ∀ᵐ r ∂clauseLegalMeasure p, ∀ q,
      finiteReadMean (halfFullKernel p.1) (pulses p.1)
        (fun u => integralVar (.openWord k P T) (s,q,p.1,u)) (pulses p.1 r.1) ≤
        tollV P T s q p.1 r.1 := by
    apply keepKernel_preserves_ae rawClauseKernel _ allFalseMarks_measurable.compl p
    rw [rawClauseKernel,ProbabilityTheory.Kernel.parallelComp_apply,
      ProbabilityTheory.Kernel.parallelComp_apply]
    exact Measure.quasiMeasurePreserving_fst.ae hγ
  filter_upwards [hp,hf,hH] with r hr hfr htr
  let _ := hfr.2.1
  let K := ProbabilityTheory.cond (clauseLegalMeasure p) (payload p ⁻¹' {payload p r})
  have ha : ∀ᵐ u ∂K,R u = R r :=
    (ProbabilityTheory.ae_cond_mem ((measurableSet_singleton _).preimage (payload_m p))).mono
      (fun _ hu => congrArg Prod.snd hu)
  let F : MarkedPath → ℝ := fun v =>
    if view s (p,r) ∈ S then integralVar (.openWord k P T) (s,(R r).2,p.1,v) else 0
  rw [finiteReadMean_eq_integral_cond]
  calc
    _ = ∫ u,F u.1 ∂K := by
      apply integral_congr_ae
      filter_upwards [ha] with u hu
      change (view s ⁻¹' S).indicator _ (p,u) = _
      rw [Set.indicator_apply,Set.mem_preimage,view_congr s (p:=p) hu]
      change (if _ then integralVar _ (s,(R u).2,p.1,u.1) else (0:ℝ)) = _
      rw [hu]
    _ ≤ _ := by
      unfold K
      rw [hr,integral_fun_fst]
      simp only [probReal_univ,one_smul]
      by_cases he : view s (p,r) ∈ S
      · simp only [F,ite_eq_left he]
        have h := htr (R r).2
        rw [finiteReadMean_eq_integral_cond] at h
        exact h
      simp only [F,ite_eq_right he,integral_zero,le_rfl]

theorem compare_payload {f g : LiteralEdgeWorld → ℝ}
    (hf : Integrable f (clauseBareLaw ⊗ₘ clauseLegalMeasure)) (hn : ∀ w, 0 ≤ f w)
    (hg : Integrable g (clauseBareLaw ⊗ₘ clauseLegalMeasure)) (hm : ∀ w, 0 ≤ g w)
    (h : ∀ᵐ p ∂clauseBareLaw, ∀ᵐ r ∂clauseLegalMeasure p,
      finiteReadMean (clauseLegalMeasure p) (payload p) (fun u => f (p,u))
        ((payload p) r) ≤ g (p,r)) :
    (∫ w, f w ∂rootedClauseWarningLaw) ≤ ∫ w, g w ∂rootedClauseWarningLaw := by
  rw [rootedClauseWarningLaw,Measure.integral_compProd hf,Measure.integral_compProd hg]
  apply integral_mono_ae (avg_int hf hn) (avg_int hg hm)
  filter_upwards [((Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf).1,
    ((Measure.integrable_compProd_iff hg.aestronglyMeasurable).mp hg).1,h] with p h₁ h₂ hp
  rw [← integral_condExp (f:=fun r => f (p,r)) (payload_m p).comap_le]
  apply integral_mono_ae integrable_condExp h₂
  filter_upwards [finiteReadMean_ae_condExp (clauseLegalMeasure p) (payload_m p) _ h₁,hp] with r hr hu
  exact hr ▸ hu

#print axioms payload_test
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

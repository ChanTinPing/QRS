module

public import TrueFourCycleEffectiveRelativeCoreVectorDrift
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter JSP960.BookPrivateCavity
open scoped Classical BigOperators Topology
noncomputable section
variable {E T : Type*} [DecidableEq T] [Fintype E] [Fintype T]

theorem effective_core_vector_drift_continuous (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ)
    (hJ : ∀ e a,Continuous (J e a)) (hJ' : ∀ e a,Continuous (J' e a)) {h S : ℝ}
    (hS : 0≤S)
    (hM : ∀ s∈Set.Icc 0 S, ∀ e, C.survive J e (effectiveLinkPhysicalTime h s)≠0)
    (hO : ∀ s∈Set.Icc 0 S, ∀ e a, C.omit J e a (effectiveLinkPhysicalTime h s)≠0) :
    Continuous (effectiveCoreVectorDrift C D J J' h S) := by
  obtain ⟨hz,hY,_⟩ := effective_core_clamped_ratios_continuous C D J J' hJ hJ' hS hM hO
  change Continuous (effectiveCoreVectorZ C D J J' h S) at hz
  change Continuous (effectiveCoreVectorY C D J J' h S) at hY
  have ht : Continuous (effectiveCoreClampedTime h S) := by
    unfold effectiveCoreClampedTime
    apply effective_core_clamp_continuous hS _ 
    apply Continuous.continuousOn
    unfold effectiveLinkPhysicalTime
    fun_prop
  have hκ : Continuous (degreeGateWindowClamp S) := by
    unfold degreeGateWindowClamp
    exact continuous_const.min (continuous_const.max continuous_id)
  have hw (e : E) (a : T) : Continuous (fun s=>effectiveCoreVectorWeight C J h S s e a) := by
    unfold effectiveCoreVectorWeight effectiveCoreTriangleWeight
    apply Continuous.mul ((Real.continuous_exp.comp (continuous_const.mul hκ)).div_const h)
    have hp : Continuous (fun s=>privateOmittedTriple C J e a (effectiveCoreClampedTime h S s)) := by
      unfold privateOmittedTriple
      apply Continuous.mul ((continuous_omit C J hJ e a).comp ht)
      exact ((continuous_omit C J hJ (C.left e a) a).comp ht).mul
        ((continuous_omit C J hJ (C.right e a) a).comp ht)
    exact hp.div ((effective_core_survive_continuous C J hJ e).comp ht)
      (fun s=>hM _ (effective_core_window_clamp_mem hS s) e)
  have hZ (e : E) : Continuous (fun s=>1+effectiveCoreVectorZ C D J J' h S s e) :=
    continuous_const.add (continuous_pi_iff.mp hz e)
  have hV (p : E×T) : Continuous (fun s=>1+effectiveCoreVectorY C D J J' h S s p) :=
    continuous_const.add (continuous_pi_iff.mp hY p)
  apply continuous_pi
  intro e
  unfold effectiveCoreVectorDrift
  apply Continuous.sub
  · exact continuous_finset_sum _ (fun a _=>(hw e a).mul (hZ e))
  · exact continuous_finset_sum _ (fun a _=>(hw e a).mul
      (((hV (e,a)).mul (hV (C.left e a,a))).mul (hV (C.right e a,a)) |>.sub (hZ e)))

#print axioms effective_core_vector_drift_continuous
end
end JSP960.TrueFourCycle

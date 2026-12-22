module

public import TrueFourCycleEffectiveRelativeCoreFields
public import TrueFourCycleEffectiveRelativeCoreDriftEnvelope
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter JSP960.BookPrivateCavity
open scoped Classical BigOperators Topology
noncomputable section
variable {E T : Type*} [DecidableEq T] [Fintype E] [Fintype T]

def effectiveCoreClampedTime (h S s : ℝ) : ℝ :=
  effectiveLinkPhysicalTime h (degreeGateWindowClamp S s)

def effectiveCoreVectorZ (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ)
    (h S : ℝ) (s : ℝ) (e : E) : ℝ :=
  effectiveCoreRootRatio C D J J' e (effectiveCoreClampedTime h S s)

def effectiveCoreVectorY (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ)
    (h S : ℝ) (s : ℝ) (a : E×T) : ℝ :=
  effectiveCoreOmittedRatio C D J J' a.1 a.2 (effectiveCoreClampedTime h S s)

def effectiveCoreVectorWeight (C : Catalog (E:=E) (T:=T)) (J : E→T→ℝ→ℝ)
    (h S : ℝ) (s : ℝ) (e : E) (a : T) : ℝ :=
  (Real.exp (2*degreeGateWindowClamp S s)/h)*effectiveCoreTriangleWeight C J e a
    (effectiveCoreClampedTime h S s)

def effectiveCoreVectorDrift (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ)
    (h S : ℝ) (s : ℝ) (e : E) : ℝ :=
  let z := effectiveCoreVectorZ C D J J' h S s
  let Y := effectiveCoreVectorY C D J J' h S s
  let w := effectiveCoreVectorWeight C J h S s e
  (∑ a∈C.offers e\D.offers e,w a*(1+z e))-
    ∑ a∈D.offers e,w a*((1+Y (e,a))*(1+Y (C.left e a,a))*(1+Y (C.right e a,a))-(1+z e))

omit [Fintype E] [Fintype T] in
set_option maxHeartbeats 1200000 in
theorem effective_core_vector_drift_actual (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ)
    (hJ : ∀ e a,Continuous (J e a)) (hJ' : ∀ e a,Continuous (J' e a))
    (hc : C.pairedOnUnit J) (hd : D.pairedOnUnit J') {h S s : ℝ}
    (hh : 0<h) (hs : s∈Set.Ioo 0 S)
    (ht : effectiveLinkPhysicalTime h s∈Set.Ioo 0 1)
    (hm : ∀ e,C.survive J e (effectiveLinkPhysicalTime h s)≠0)
    (hO : ∀ e a,C.omit J e a (effectiveLinkPhysicalTime h s)≠0)
    (hSub : ∀ e,D.offers e⊆C.offers e)
    (hL : ∀ e a,a∈D.offers e → D.left e a=C.left e a)
    (hR : ∀ e a,a∈D.offers e → D.right e a=C.right e a) :
    HasDerivAt (effectiveCoreVectorZ C D J J' h S)
      (effectiveCoreVectorDrift C D J J' h S s) s := by
  apply hasDerivAt_pi.mpr
  intro e
  have hDeriv := effective_relative_core_phase_drift C D J J' hJ hJ' hc hd e hh ht
    (hm e) (hSub e) (hL e) (hR e) hO
  have hE := effective_core_clamp_eventually_eq
    (fun v=>effectiveCoreRootRatio C D J J' e (effectiveLinkPhysicalTime h v)) hs
  have hD := hE.hasDerivAt_iff.mpr hDeriv
  simpa only [effectiveCoreVectorDrift,effectiveCoreVectorWeight,effectiveCoreVectorZ,
    effectiveCoreVectorY,effectiveCoreClampedTime,effective_core_window_clamp_eq ⟨hs.1.le,hs.2.le⟩] using hD

#print axioms effective_core_vector_drift_actual
end
end JSP960.TrueFourCycle

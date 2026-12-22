module

public import TrueFourCycleEffectiveRelativeCoreDrift
public import TrueFourCycleEffectiveLinkTimeRecovered
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section
variable {E T : Type*} [DecidableEq T]

set_option maxHeartbeats 1000000 in
theorem effective_relative_core_phase_drift (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ)
    (hJ : ∀ e a,Continuous (J e a)) (hJ' : ∀ e a,Continuous (J' e a))
    (hc : C.pairedOnUnit J) (hd : D.pairedOnUnit J') (e : E)
    {h v : ℝ} (hh : 0<h)
    (ht : effectiveLinkPhysicalTime h v∈Set.Ioo 0 1)
    (hm : C.survive J e (effectiveLinkPhysicalTime h v)≠0)
    (hSub : D.offers e⊆C.offers e)
    (hLeft : ∀ a∈D.offers e,D.left e a=C.left e a)
    (hRight : ∀ a∈D.offers e,D.right e a=C.right e a)
    (hOmit : ∀ f a,C.omit J f a (effectiveLinkPhysicalTime h v)≠0) :
    let t := effectiveLinkPhysicalTime h v
    let z := effectiveCoreRootRatio C D J J' e t
    let Z := fun f a=>effectiveCoreOmittedRatio C D J J' f a t
    let w := fun a=>(Real.exp (2*v)/h)*effectiveCoreTriangleWeight C J e a t
    HasDerivAt (fun s=>effectiveCoreRootRatio C D J J' e (effectiveLinkPhysicalTime h s))
      ((∑ a∈C.offers e \ D.offers e,w a*(1+z))-
      ∑ a∈D.offers e,w a*((1+Z e a)*(1+Z (C.left e a) a)*(1+Z (C.right e a) a)-(1+z))) v := by
  intro t z Z w
  have hD := effective_relative_core_root_drift C D J J' hJ hJ' hc hd e ht hm hSub hLeft hRight hOmit
  have hDeriv := hD.comp v (effective_link_physical_time_deriv h v hh)
  change HasDerivAt (fun s => effectiveCoreRootRatio C D J J' e (effectiveLinkPhysicalTime h s)) _ v at hDeriv
  convert hDeriv using 1
  unfold w
  simp only [mul_assoc,←Finset.mul_sum,←mul_sub]
  ring

#print axioms effective_relative_core_phase_drift
end
end JSP960.TrueFourCycle


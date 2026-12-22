module

public import TrueFourCycleEffectiveRelativeDirectedCatalogue
public import TrueFourCycleNormalizedDrift
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section
variable {E T : Type*} [DecidableEq T]

def effectiveCoreRootRatio (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ)
    (e : E) (t : ℝ) : ℝ := D.survive J' e t/C.survive J e t-1

def effectiveCoreOmittedRatio (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ)
    (e : E) (a : T) (t : ℝ) : ℝ := D.omit J' e a t/C.omit J e a t-1

def effectiveCoreTriangleWeight (C : Catalog (E:=E) (T:=T)) (J : E→T→ℝ→ℝ)
    (e : E) (a : T) (t : ℝ) : ℝ :=
  privateOmittedTriple C J e a t / C.survive J e t

set_option maxHeartbeats 1200000 in
theorem effective_relative_core_root_drift (C D : Catalog (E:=E) (T:=T)) (J J' : E→T→ℝ→ℝ)
    (hJ : ∀ e a,Continuous (J e a)) (hJ' : ∀ e a,Continuous (J' e a))
    (hc : C.pairedOnUnit J) (hd : D.pairedOnUnit J') (e : E)
    {t : ℝ} (ht : t∈Set.Ioo 0 1) (hm : C.survive J e t≠0)
    (hSub : D.offers e⊆C.offers e)
    (hLeft : ∀ a∈D.offers e,D.left e a=C.left e a)
    (hRight : ∀ a∈D.offers e,D.right e a=C.right e a)
    (hOmit : ∀ f a,C.omit J f a t≠0) :
    let z := effectiveCoreRootRatio C D J J' e t
    let Z := fun f a=>effectiveCoreOmittedRatio C D J J' f a t
    let w := fun a=>effectiveCoreTriangleWeight C J e a t
    HasDerivAt (effectiveCoreRootRatio C D J J' e)
      ((∑ a∈C.offers e \ D.offers e,w a*(1+z))-
      ∑ a∈D.offers e,w a*((1+Z e a)*(1+Z (C.left e a) a)*(1+Z (C.right e a) a)-(1+z))) t := by
  intro z Z w
  have hC := private_survive_hasDerivAt C J hJ hc e ht
  have hD := private_survive_hasDerivAt D J' hJ' hd e ht
  have hDer := (hD.div hC hm).sub_const (1:ℝ)
  change HasDerivAt (effectiveCoreRootRatio C D J J' e) _ t at hDer
  convert hDer using 1
  simp only [mul_neg,neg_mul,sub_neg_eq_add]
  let m := C.survive J e t
  let b := D.survive J' e t
  let V := fun a=>privateOmittedTriple C J e a t
  let U := fun a=>privateOmittedTriple D J' e a t
  have hOld (a : T) : w a*(1+z)=b/m^2*V a := by
    unfold w z effectiveCoreTriangleWeight effectiveCoreRootRatio V m b
    field_simp [hm]; ring
  have hNew (a : T) (ha : a∈D.offers e) :
      w a*((1+Z e a)*(1+Z (C.left e a) a)*(1+Z (C.right e a) a)-(1+z))=
      U a/m-b/m^2*V a := by
    have hCancel {a b c A B C m : ℝ} (ha : a≠0) (hb : b≠0) (hc : c≠0) (hm : m≠0) :
        (a*(b*c)/m)*((A/a)*(B/b)*(C/c))=A*(B*C)/m := by
      field_simp [ha,hb,hc,hm]
    have hProd : w a*((1+Z e a)*(1+Z (C.left e a) a)*(1+Z (C.right e a) a))=U a/m := by
      have hRatio (f : E) : 1+Z f a=D.omit J' f a t/C.omit J f a t := by
        unfold Z effectiveCoreOmittedRatio
        ring
      rw [hRatio,hRatio,hRatio]
      unfold w effectiveCoreTriangleWeight U privateOmittedTriple
      rw [hLeft a ha,hRight a ha]
      exact hCancel (hOmit e a) (hOmit (C.left e a) a) (hOmit (C.right e a) a) hm
    rw [mul_sub,hProd,hOld]
  simp_rw [hOld]
  rw [Finset.sum_congr rfl hNew,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have hSplit : (∑ a∈C.offers e \ D.offers e,V a)+(∑ a∈D.offers e,V a)=∑ a∈C.offers e,V a :=
    Finset.sum_sdiff hSub
  have hm' : m≠0 := hm
  have hSum : (∑ a∈D.offers e,U a/m)=(∑ a∈D.offers e,U a)/m := (Finset.sum_div _ _ _).symm
  rw [hSum]
  change b/m^2*(∑ a∈C.offers e \ D.offers e,V a)-
    ((∑ a∈D.offers e,U a)/m-b/m^2*(∑ a∈D.offers e,V a)) =
    _ 
  rw [show b/m^2*(∑ a∈C.offers e \ D.offers e,V a)-
      ((∑ a∈D.offers e,U a)/m-b/m^2*(∑ a∈D.offers e,V a)) =
      b/m^2*((∑ a∈C.offers e \ D.offers e,V a)+(∑ a∈D.offers e,V a))-
       (∑ a∈D.offers e,U a)/m by ring,hSplit]
  unfold V U m b
  field_simp [hm]; ring

#print axioms effective_relative_core_root_drift
end
end JSP960.TrueFourCycle


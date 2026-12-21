module

public import TrueFourCycleEffectiveRelativeCoreDrift
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterNormalized
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

omit [Fintype E] [Fintype T] in
set_option maxHeartbeats 1000000 in
theorem effective_core_weight_eq_original_face_exp
    (C : Catalog (E:=E) (T:=T)) (M : C(ClockWindow,(E×T)→ℝ))
    {h s : ℝ} (e : E) (a : T)
    (he : a∈C.offers e) (hb : a∈C.offers (C.left e a)) (hc : a∈C.offers (C.right e a))
    (hHit : ∀ e q,q∈C.offers e → degreeGateNormalHit M h e q s<1) :
    let t := degreeGateTime h s
    let Z : E→ℝ := fun f=>C.degreeGateNormalLog M h f s
    let Y : E→ℝ := fun f=>degreeGateNormalHit M h f a s
    (Real.exp (2*s)/h) * effectiveCoreTriangleWeight C (extendMap M) e a t =
      (Real.exp (Z (C.left e a)+Z (C.right e a)-Real.log (1-Y e)-
        Real.log (1-Y (C.left e a))-Real.log (1-Y (C.right e a))))/h := by
  intro t Z Y
  have hSurv : C.survive (extendMap M) e t=Real.exp (-s+Z e) := by
    change degreeGateRegularProduct (C.offers e) (degreeGateNormalHit M h e) s=_
    exact degree_gate_regular_product_log _ _ _ (hHit e)
  have hE (f : E) (hf : a∈C.offers f) :
      C.omit (extendMap M) f a t=
        Real.exp (-s+Z f-Real.log (1-Y f)) := by
    have hP : 0<1-Y f := sub_pos.mpr (hHit f a hf)
    rw [degree_gate_normalized_omission C M h s f a hf (hHit f),
      Real.exp_sub,Real.exp_log hP]
  unfold effectiveCoreTriangleWeight privateOmittedTriple
  rw [hSurv,hE e he,hE (C.left e a) hb,hE (C.right e a) hc]
  rw [div_mul_div_comm,←Real.exp_add,←Real.exp_add,←Real.exp_add]
  have hExp (x y : ℝ) : Real.exp x/(h*Real.exp y)=Real.exp (x-y)/h := by
    rw [Real.exp_sub]
    ring
  rw [hExp]
  congr 2
  ring

#print axioms effective_core_weight_eq_original_face_exp
end
end JSP960.TrueFourCycle


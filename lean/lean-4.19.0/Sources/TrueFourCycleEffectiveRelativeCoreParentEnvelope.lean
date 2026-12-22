module

public import TrueFourCycleEffectiveRelativeCoreKeptParent
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section
variable {E T : Type*} [DecidableEq T]

theorem effective_core_parent_envelope (C D : Catalog (E:=E) (T:=T))
    (J J' : E→T→ℝ→ℝ) (e : E) (a : T) {t h S W x y : ℝ}
    (hh : 0<h) (hS : 0≤S) (hx : 0≤x) (hy : 0≤y)
    (hSub : D.offers e⊆C.offers e)
    (hM : C.survive J e t≠0)
    (hOld : effectiveRowPresentHit C J e a t≤1/4)
    (hNew : effectiveRowPresentHit D J' e a t<1)
    (hxB : x≤1/8)
    (hRoot : |effectiveCoreRootRatio C D J J' e t|≤x)
    (hStop : |effectiveCoreOmittedRatio C D J J' e a t-effectiveCoreRootRatio C D J J' e t|≤1/8)
    (hPast : 0≤W ∧ W≤S)
    (hGone : a∈C.offers e → |J e a t|≤8*S/h)
    (hKept : a∈D.offers e → |J' e a t-J e a t|≤(48*W/h)*(x+y)) :
    |effectiveCoreOmittedRatio C D J J' e a t-effectiveCoreRootRatio C D J J' e t|≤
      (192*S/h)*(1+x+y) := by
  apply (effective_core_catalogue_parent_stop C D J J' e a t hM hOld hNew hxB hRoot hStop).2.trans
  have hLarge : 0≤S/h := div_nonneg hS hh.le
  by_cases hD : a∈D.offers e
  · unfold effectiveRowPresentHit
    rw [ite_eq_left hD,ite_eq_left (hSub hD)]
    have H := mul_le_mul_of_nonneg_left (hKept hD) (by norm_num : (0:ℝ)≤4)
    refine H.trans ?_
    calc
      _ ≤ 4*((48*S/h)*(x+y)) := by
        gcongr
        exact hPast.2
      _ ≤ _ := by
        rw [show 4*(48*S/h*(x+y))=(192*S/h)*(x+y) by ring]
        gcongr
        linarith
  · by_cases hC : a∈C.offers e
    · unfold effectiveRowPresentHit
      rw [ite_eq_right hD,ite_eq_left hC,zero_sub,abs_neg]
      refine (mul_le_mul_of_nonneg_left (hGone hC) (by norm_num)).trans ?_
      have H : (1:ℝ)≤1+x+y := by linarith
      calc
        _ ≤ 192*S/h := by
          convert mul_le_mul_of_nonneg_right (show (32:ℝ)≤192 by norm_num) hLarge using 1 <;> ring
        _ = (192*S/h)*1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left H (by positivity)
    · unfold effectiveRowPresentHit
      rw [ite_eq_right hD,ite_eq_right hC,sub_self,abs_zero,mul_zero]
      positivity

#print axioms effective_core_parent_envelope
end
end JSP960.TrueFourCycle

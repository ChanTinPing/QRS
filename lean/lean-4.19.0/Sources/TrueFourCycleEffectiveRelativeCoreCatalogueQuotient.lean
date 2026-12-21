module

public import TrueFourCycleEffectiveRelativeCoreStopQuotient
public import TrueFourCycleEffectiveRelativeCoreDrift
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

variable {E T : Type*} [DecidableEq T]

theorem effective_core_catalogue_parent_stop (C D : Catalog (E:=E) (T:=T))
    (J J' : E → T → ℝ → ℝ) (e : E) (a : T) (t : ℝ) {x : ℝ}
    (hm : C.survive J e t≠0) (hOld : effectiveRowPresentHit C J e a t≤1/4)
    (hNew : effectiveRowPresentHit D J' e a t<1)
    (hx : x≤1/8)
    (hz : |effectiveCoreRootRatio C D J J' e t|≤x)
    (hZ : |effectiveCoreOmittedRatio C D J J' e a t-effectiveCoreRootRatio C D J J' e t|≤1/8) :
    let z := effectiveCoreRootRatio C D J J' e t
    let Z := effectiveCoreOmittedRatio C D J J' e a t
    let c := effectiveRowPresentHit C J e a t
    let d := effectiveRowPresentHit D J' e a t
    d≤1/2 ∧ |Z-z|≤4*|d-c| := by
  intro z Z c d
  change c≤1/4 at hOld
  change d<1 at hNew
  have hc : 1-c≠0 := (show 0<1-c by linarith only [hOld]).ne'
  have hd : 1-d≠0 := (show 0<1-d by linarith only [hNew]).ne'
  have hQuot : 1+Z=(1+z)*(1-c)/(1-d) := by
    dsimp only [z,Z,effectiveCoreRootRatio,effectiveCoreOmittedRatio]
    rw [effective_omitted_slot_quotient C J e a t (by change c<1; linarith only [hOld]),
      effective_omitted_slot_quotient D J' e a t hNew]
    change 1+(D.survive J' e t/(1-d)/(C.survive J e t/(1-c))-1)=_
    field_simp [hc,hd,hm]
    ring_nf
    simp
  have hStop := effective_core_parent_denominator_of_relative_stop (hz.trans hx) hZ hOld hNew hQuot
  exact ⟨hStop,effective_core_parent_abs_of_stopped (by linarith only [hx]) hz hStop hQuot⟩

#print axioms effective_core_catalogue_parent_stop
end
end JSP960.TrueFourCycle

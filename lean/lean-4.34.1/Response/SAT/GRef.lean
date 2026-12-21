module

public import Response.SAT.GArc
public import Response.SAT.GMoving
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open Reflection
open Classical in
def atNode (p : Node) : Domain :=
  if h : ok p then (⟨p.2,h.1⟩,⟨p.1.1.val,p.1.1.property.1,h.2⟩)
  else (⟨1,by simp⟩,⟨0,by simp⟩)

def amp (p : Node) := max (mass p) 0
def ref (ρ : Law) (p q : Node) := amp p*amp q*core ρ (atNode p) (atNode q)
def billAt (p q : Node) (b : Base) (Z Y : UnitInterval) :=
  amp p*amp q * raw (post b) (pre b) (atNode p) (atNode q) Y Z
def pay (ρ : Law) (A : ChannelLaw) (p q : Node) :=
  ∑ o : Bool, ∫ s, (∫ Z, (∫ Y, billAt p q (o,s) Z Y ∂ρ.toMeasure)
    ∂ρ.toMeasure) ∂coupled A A

theorem atNode_eq {p : Node} (h : ok p) :
    u (atNode p) = p.2 ∧ v (atNode p) = p.1.1.val ∧ amp p = mass p := by
  simp [u,v,atNode,h,amp,max_eq_left (mass_mem h.1).1]

theorem ok_meas : MeasurableSet {z | ok z} :=
  (measurable_snd measurableSet_Ioc).inter (measurableSet_lt
    (measurable_subtypeVal.comp (measurable_fst.comp measurable_fst)) measurable_const)

@[fun_prop] theorem amp_meas : Measurable amp := by
  unfold amp mass Green.kernel
  fun_prop

@[fun_prop] theorem u_meas : Measurable (fun p => u (atNode p)) := by
  classical
  have he : (fun p => u (atNode p)) = fun p => if ok p then p.2 else 1 := by
    funext p
    by_cases h : ok p <;> simp [u,atNode,h]
  rw [he]
  exact Measurable.ite ok_meas measurable_snd measurable_const

@[fun_prop] theorem v_meas : Measurable (fun p => v (atNode p)) := by
  classical
  have he : (fun p => v (atNode p)) = fun p => if ok p then p.1.1.val else 0 := by
    funext p
    by_cases h : ok p <;> simp [v,atNode,h]
  rw [he]
  exact Measurable.ite ok_meas (by fun_prop) measurable_const

theorem axis_meas (ρ : Law) : Measurable (axis ρ) :=
  ((show Measurable (Function.uncurry (fun t : ℝ => fun y : UnitInterval =>
    y.val/(1-t*y.val))) by unfold Function.uncurry; fun_prop).stronglyMeasurable.integral_prod_right'
      (ν := ρ.toMeasure)).measurable

theorem ref_meas (ρ : Law) : Measurable (Function.uncurry (ref ρ)) := by
  exact ((amp_meas.comp measurable_fst).mul (amp_meas.comp measurable_snd)).mul
    ((measurable_const.div ((measurable_const.sub
      ((measurable_const.sub (u_meas.comp measurable_fst)).mul
        (measurable_const.sub (u_meas.comp measurable_snd)))).pow_const 3)).mul
      ((axis_meas ρ).comp ((v_meas.comp measurable_fst).mul (v_meas.comp measurable_snd))))

end Response.SAT.Frame
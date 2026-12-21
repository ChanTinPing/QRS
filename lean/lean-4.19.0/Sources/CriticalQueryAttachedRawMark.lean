module

public import CriticalQueryMaximalMarkCoupling
@[expose] public section

/-! Lift the maximal raw/genuine coupling back to actual child labels by
conditioning on the deterministic genuine-mark readout. The labels are
drawn first under their unmodified physical law; only the mark uses a
fresh conditional coin. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {Z A : Type*} [Fintype Z] [Fintype A] [DecidableEq A]

theorem finite_law_eq_of_path_means {X : Type*} [Fintype X]
    (P Q : FiniteLaw X) (h : ∀ f,pathMean P f=pathMean Q f) : P=Q := by
  classical
  apply eqLaw_of_mass
  funext x
  have he (R : FiniteLaw X) :
      pathMean R (fun y=>if y=x then 1 else 0)=R.mass x := by
    unfold pathMean
    simp only [mul_ite,mul_one,mul_zero,←sum_filter]
    have hS : (univ : Finset X).filter (fun y=>y=x)={x} := by ext z; simp
    rw [hS,sum_singleton]
  rw [←he P,←he Q,h]

def attachRawMark (P : FiniteLaw Z) (genuine : Z→A) (Q : FiniteLaw A) (a0 : A)
    (z : Z) : FiniteLaw A := fiberUpdate (overlapJoint (mapLaw P genuine) Q) a0 (genuine z)

theorem attached_exact_mark_pair (P : FiniteLaw Z) (genuine : Z→A) (Q : FiniteLaw A) (a0 : A) :
    mapLaw (join P (attachRawMark P genuine Q a0)) (fun za=> (genuine za.1,za.2)) =
      overlapJoint (mapLaw P genuine) Q := by
  apply finite_law_eq_of_path_means
  intro f
  set U := overlapJoint (mapLaw P genuine) Q
  let J := fun a=>fiberUpdate U a0 a
  rw [pathMean_mapLaw,pathMean_join_exact,←join_fiberUpdate U a0,pathMean_join_exact]
  change (∑ z,P.mass z*pathMean (J (genuine z)) (fun a=>f (genuine z,a))) =
    ∑ a,(mapLaw U Prod.fst).mass a*pathMean (J a) (fun b=>f (a,b))
  have he : mapLaw U Prod.fst=mapLaw P genuine := overlap_joint_first _ _
  rw [he]
  change (∑ z,P.mass z*pathMean (J (genuine z)) (fun a=>f (genuine z,a))) =
    pathMean (mapLaw P genuine) (fun a=>pathMean (J a) (fun b=>f (a,b)))
  rw [pathMean_mapLaw]
  rfl

theorem attached_raw_mark_marginal (P : FiniteLaw Z) (genuine : Z→A) (Q : FiniteLaw A) (a0 : A) :
    mapLaw (join P (attachRawMark P genuine Q a0)) Prod.snd=Q := by
  apply finite_law_eq_of_path_means
  intro f
  have h := congrArg (fun R=>pathMean (mapLaw R Prod.snd) f)
    (attached_exact_mark_pair P genuine Q a0)
  dsimp only at h
  rw [overlap_joint_second] at h
  rw [pathMean_mapLaw]
  rw [pathMean_mapLaw,pathMean_mapLaw] at h
  simpa only [Function.comp_apply] using h

theorem attached_raw_mark_mismatch (P : FiniteLaw Z) (genuine : Z→A) (Q : FiniteLaw A) (a0 : A) :
    probability (join P (attachRawMark P genuine Q a0)) (fun za=>genuine za.1≠za.2)=
      halfMassL1 (mapLaw P genuine) Q := by
  classical
  rw [←overlap_joint_disagreement (mapLaw P genuine) Q,←attached_exact_mark_pair P genuine Q a0]
  have h (R : FiniteLaw (A×A)) :
      probability R (fun za=>za.1≠za.2)=pathMean R (fun za=>if za.1≠za.2 then 1 else 0) := by
    unfold probability pathMean
    exact sum_congr rfl fun a _=>by by_cases hh : a.1=a.2 <;> simp [hh]
  rw [h,pathMean_mapLaw]
  unfold probability pathMean
  exact sum_congr rfl fun z _=>by by_cases hh : genuine z.1=z.2 <;> simp [hh]

#print axioms attached_raw_mark_mismatch
end
end JSP960.CriticalQuery.Predictable

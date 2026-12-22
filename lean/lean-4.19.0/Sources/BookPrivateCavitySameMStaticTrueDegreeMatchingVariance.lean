module

public import BookPrivateCavitySameMStaticTrueDegreeMatchingGrid
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped BigOperators
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

def linkScheduleMean (pay : Finset V→ℝ) : List ((V×V)×ℝ)→Finset V→ℝ
  | []=>pay
  | (e,β)::r=>linkValueOneClock e β (linkScheduleMean pay r)

def linkScheduleValue (r : List ((V×V)×ℝ)) (S : Finset V) : ℝ :=
  linkScheduleMean (fun U=>(U.card:ℝ)) r S

def linkScheduleVariance (r : List ((V×V)×ℝ)) (S : Finset V) : ℝ :=
  linkScheduleMean (fun U=>(U.card:ℝ)^2) r S-(linkScheduleValue r S)^2

theorem linkScheduleMean_cons (pay : Finset V→ℝ)
    (r : List ((V×V)×ℝ)) (S : Finset V) (e : V×V) (β : ℝ) :
    linkScheduleMean pay ((e,β)::r) S=
      if e.1∈S ∧ e.2∈S then
        (1-β)*linkScheduleMean pay r S+β*linkScheduleMean pay r (afterLinkPair S e)
      else linkScheduleMean pay r S := by
  rw [show linkScheduleMean pay ((e,β)::r) S=linkValueOneClock e β (linkScheduleMean pay r) S from rfl]
  by_cases h : e.1∈S ∧ e.2∈S
  · simp only [linkValueOneClock,ite_eq_left h,linkJump]
    ring
  · simp [linkValueOneClock,h]

theorem link_schedule_exact_variance_innovation (r : List ((V×V)×ℝ)) (S : Finset V)
    (e : V×V) (β : ℝ) :
    linkScheduleVariance ((e,β)::r) S =
      if e.1∈S ∧ e.2∈S then
        (1-β)*linkScheduleVariance r S+β*linkScheduleVariance r (afterLinkPair S e)+
          β*(1-β)*(linkJump (linkScheduleValue r) S e)^2
      else linkScheduleVariance r S := by
  unfold linkScheduleVariance linkScheduleValue
  rw [linkScheduleMean_cons,linkScheduleMean_cons]
  by_cases h : e.1∈S ∧ e.2∈S
  · simp only [ite_eq_left h,linkJump]
    ring
  · simp [h]

def linkScheduleInnovations : List ((V×V)×ℝ)→Finset V→ℝ
  | []=>fun _=>0
  | (e,β)::r=>fun S=>
    if e.1∈S ∧ e.2∈S then
      (1-β)*linkScheduleInnovations r S+β*linkScheduleInnovations r (afterLinkPair S e)+
        β*(1-β)*(linkJump (linkScheduleValue r) S e)^2
    else linkScheduleInnovations r S

theorem link_schedule_variance_telescopes (r : List ((V×V)×ℝ)) (S : Finset V) :
    linkScheduleVariance r S=linkScheduleInnovations r S := by
  induction r generalizing S with
  | nil => simp [linkScheduleVariance,linkScheduleValue,linkScheduleMean,linkScheduleInnovations]
  | cons x r ih =>
    obtain ⟨e,β⟩ := x
    rw [link_schedule_exact_variance_innovation]
    simp only [linkScheduleInnovations,ih]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

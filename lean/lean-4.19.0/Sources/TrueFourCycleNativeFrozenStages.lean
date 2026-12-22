module

public import TrueFourCycleNativeCorePinSlice
public import TrueFourCycleStoppedMixedNativeAssay
@[expose] public section

/-! A stopped owned-clock program on the physical bank is the genuine
accepted-history scanner with an explicit per-job function of the
physical triangle type. In particular the attempted next alias is not
an extra accepted read and the old native assay extractor applies. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {O C Rep : Type*} {g : Graph} {os : List Offer}

structure PhysicalTimedStage (C Rep : Type*) where
  root : C
  horizon : ℝ
  select : Offer → Rep

def PhysicalTimedStage.owned (J : PhysicalTimedStage C Rep) (P : Presentation O C g os) :
    OwnedTimedJob O C Rep := ⟨J.root,J.horizon,J.select∘P.kind⟩

def PhysicalTimedStage.actual (J : PhysicalTimedStage C Rep) (P : Presentation O C g os)
    (x : Offer→Rep→ℝ) : MixedJob O C ℝ :=
  ⟨fun o => x (P.kind o) (J.select (P.kind o)),J.root,J.horizon⟩

theorem actual_stages_offer_only (P : Presentation O C g os)
    (Js : List (PhysicalTimedStage C Rep)) (x : Offer→Rep→ℝ) :
    ∃ prio : MixedJob O C ℝ→Offer→ℝ,
      ∀ J∈Js.map (fun a=>a.actual P x),J.get=prio J∘P.kind := by
  classical
  have h (J : MixedJob O C ℝ) (hJ : J∈Js.map (fun a=>a.actual P x)) :
      ∃ pr : Offer→ℝ, J.get=pr∘P.kind := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hJ
    exact ⟨fun u => x u (a.select u),rfl⟩
  exact ⟨fun J => if hJ : J∈Js.map (fun a=>a.actual P x) then (h J hJ).choose else fun _=>0,
    fun J hJ => by simp only [dite_eq_left hJ]; exact (h J hJ).choose_spec⟩

theorem finiteTimedHistory_physical_stages (P : Presentation O C g os)
    (core : Finset Offer) (kind : O→OfferType os) (owner : O→HostEdge g)
    (hKind : ∀ o,(kind o).val=P.kind o)
    (D : ℕ) (Js : List (PhysicalTimedStage C Rep)) (x : Offer→Rep→ℝ) :
    ((finiteTimedHistory P core kind owner D (Js.map (fun J=>J.owned P))).run
      (fun q => x (finitePhysicalKey q).1.val (finitePhysicalKey q).2)).1 =
      mixedTrace P D (Js.map (fun J=>J.actual P x)) := by
  classical
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    let y := fun q : FiniteOwnedKey g os Rep =>
      x (finitePhysicalKey q).1.val (finitePhysicalKey q).2
    have hGet :
        y ∘ (fun o=>finiteOwnedKey core (kind o) (owner o) ((J.owned P).slot o)) =
        (J.actual P x).get := by
      funext o
      simp only [y,Function.comp_apply,finitePhysicalKey,finiteOwnedKey,
        PhysicalTimedStage.owned,PhysicalTimedStage.actual,hKind]
    simp only [List.map_cons,finiteTimedHistory,run_bind,finiteTimedJob,relabel_runs,
      annotatedTimed_runs,ih,mixedTrace,mixedJobTrace]
    rw [show ((fun q => x (finitePhysicalKey q).1.val (finitePhysicalKey q).2) ∘
      fun o=>finiteOwnedKey core (kind o) (owner o) ((J.owned P).slot o)) =
        (J.actual P x).get from hGet]
    rfl

theorem physical_stages_stopped_trace_prefix [DecidableEq Rep]
    (P : Presentation O C g os) (core : Finset Offer)
    (kind : O→OfferType os) (owner : O→HostEdge g) (hKind : ∀ o,(kind o).val=P.kind o)
    (D : ℕ) (Js : List (PhysicalTimedStage C Rep)) (x : Offer→Rep→ℝ)
    (r q : FiniteOwnedKey g os Rep) (d e : Action C O) :
    let y := fun q : FiniteOwnedKey g os Rep => x (finitePhysicalKey q).1.val (finitePhysicalKey q).2
    let U := finiteTimedHistory P core kind owner D (Js.map (fun a=>a.owned P))
    let S := (U.stopWithMarkers finitePhysicalKey (fun _=>none)).run y
    S.2=.inr ((r,d),(q,e)) →
      S.1++[e] <+: mixedTrace P D (Js.map (fun a=>a.actual P x)) := by
  classical
  intro y U S hS
  rw [←finiteTimedHistory_physical_stages P core kind owner hKind D Js x]
  exact stopped_marker_alias_next finitePhysicalKey y (fun _=>none) U r q d e hS

theorem physical_stages_frozen_stopped_trace_prefix [DecidableEq Rep]
    (P : Presentation O C g os) (core : Finset Offer)
    (kind : O→OfferType os) (owner : O→HostEdge g) (hKind : ∀ o,(kind o).val=P.kind o)
    (D : ℕ) (Js : List (PhysicalTimedStage C Rep)) (x : Offer→Rep→ℝ)
    (pins : Offer→Rep→Option ℝ) (hp : ∀ t s,pins t s≠none→t∈core)
    (r q : FiniteOwnedKey g os Rep) (d e : Action C O) :
    let p := fun u : FinitePhysicalKey os Rep => pins u.1.val u.2
    let y := fun q : FiniteOwnedKey g os Rep => x (finitePhysicalKey q).1.val (finitePhysicalKey q).2
    let U := finiteTimedHistory P core kind owner D (Js.map (fun a=>a.owned P))
    let S := ((U.freezeAnnotated (p∘finitePhysicalKey)).stopWithMarkers finitePhysicalKey (fun _=>none)).run y
    S.2=.inr ((r,d),(q,e)) →
      S.1++[e] <+: mixedTrace P D (Js.map (fun a=>a.actual P (fun t s=>(pins t s).getD (x t s)))) := by
  classical
  intro p y U S hS
  have hSame : S = (U.stopWithMarkers finitePhysicalKey (fun _=>none)).run
      (fun q => (pins (finitePhysicalKey q).1.val (finitePhysicalKey q).2).getD
        (x (finitePhysicalKey q).1.val (finitePhysicalKey q).2)) := by
    exact finite_owned_core_preset_keeps_first_alias P core kind owner D
      (Js.map (fun a=>a.owned P)) p (fun u=>hp u.1.val u.2) y
  have h := physical_stages_stopped_trace_prefix P core kind owner hKind D Js
    (fun t s=>(pins t s).getD (x t s)) r q d e ((congrArg Prod.snd hSame).symm.trans hS)
  rw [hSame]
  exact h

end
end JSP960.TrueFourCycle


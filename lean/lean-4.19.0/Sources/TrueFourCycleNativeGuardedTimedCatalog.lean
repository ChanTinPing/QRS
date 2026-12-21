module

public import TrueFourCycleNativeGuardedBind
public import TrueFourCycleNativeLogicalCoreSplit
@[expose] public section

/-! Geometry-stopped catalogue substitution. An alternative
catalogue is allowed to differ at hypothetical future calls, but
cannot alter the stopped transcript if it agrees at every reached
caller. A rejected invocation never installs the new caller. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open AnnotatedProgram
open scoped List
variable {O C V : Type*} [LinearOrder V]

set_option maxHeartbeats 2200000 in
theorem guardedTimedBatch_congr_at_entered_children
    (p₁ p₂ : O→V→EventScanner C O V)
    (get : O→V) (guard : List (Action C O)→Action C O→Bool)
    (ok : O→Prop)
    (hLocal : ∀ o v (pre : List (Action C O)),ok o →
      (∀ c a,Action.invoke c a∈((p₁ o v).stopAtMarkerGuard guard pre |>.run get).1 → ok a) →
      ((p₁ o v).stopAtMarkerGuard guard pre).run get=
      ((p₂ o v).stopAtMarkerGuard guard pre).run get)
    (c : C) (t : V) (qs : List (O×V)) (pre : List (Action C O))
    (hAll : ∀ d a,Action.invoke d a∈((annotatedTimedBatch p₁ c t qs).stopAtMarkerGuard guard pre |>.run get).1 → ok a) :
    ((annotatedTimedBatch p₁ c t qs).stopAtMarkerGuard guard pre).run get =
      ((annotatedTimedBatch p₂ c t qs).stopAtMarkerGuard guard pre).run get := by
  induction qs generalizing pre with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨o,v⟩ := q
    by_cases hv : v<t
    · let e := Action.invoke c o
      by_cases hG : guard pre e=true
      · simp [annotatedTimedBatch,hv,stopAtMarkerGuard,hG,e,run]
      · have hg : guard pre e=false := Bool.eq_false_iff.mpr hG
        let pre' := pre++[e]
        let cont₁ (a : Bool) : EventScanner C O V :=
          if a then .stop false else annotatedTimedBatch p₁ c t qs
        let cont₂ (a : Bool) : EventScanner C O V :=
          if a then .stop false else annotatedTimedBatch p₂ c t qs
        let A := (p₁ o v).bind cont₁
        let B := (p₂ o v).bind cont₂
        have hAll' : ∀ d a,Action.invoke d a∈e::((A.stopAtMarkerGuard guard pre').run get).1 → ok a := by
          intro d a hM
          apply hAll d a
          simpa [annotatedTimedBatch,hv,stopAtMarkerGuard,hg,e,pre',A,cont₁,run] using hM
        have hRoot : ok o := hAll' c o List.mem_cons_self
        have hCh (d : C) (a : O)
            (ha : Action.invoke d a∈(((p₁ o v).stopAtMarkerGuard guard pre').run get).1) : ok a :=
          hAll' d a (List.mem_cons_of_mem _ (first_stopped_bind_log_subset guard get pre' (p₁ o v) cont₁ ha))
        have hEq := hLocal o v pre' hRoot hCh
        have hBind : ((A.stopAtMarkerGuard guard pre').run get)=((B.stopAtMarkerGuard guard pre').run get) := by
          unfold A B
          rw [markerGuard_bind_run,markerGuard_bind_run,←hEq]
          let first := ((p₁ o v).stopAtMarkerGuard guard pre').run get
          cases hF : first.2 with
          | inr _ => simp only [show ((p₁ o v).stopAtMarkerGuard guard pre' |>.run get).2 = _ from hF]
          | inl a =>
            have he : ((p₁ o v).stopAtMarkerGuard guard pre' |>.run get).2 = .inl a := hF
            cases a
            · have hLater (d : C) (a : O)
                  (ha : Action.invoke d a∈(((annotatedTimedBatch p₁ c t qs).stopAtMarkerGuard
                    guard (pre'++first.1)).run get).1) : ok a := by
                apply hAll' d a
                refine List.mem_cons_of_mem _ ?_
                change _∈((A.stopAtMarkerGuard guard pre').run get).1
                unfold A
                rw [markerGuard_bind_run]
                simp only [he,cont₁,Bool.false_eq_true,if_false]
                exact List.mem_append_right _ ha
              simp only [he,cont₁,cont₂,Bool.false_eq_true,if_false]
              exact congrArg (fun z : List (Action C O)×(Bool⊕Action C O)=>(first.1++z.1,z.2))
                (ih (pre'++first.1) hLater)
            · simp [he,cont₁,cont₂]
        simpa [annotatedTimedBatch,hv,stopAtMarkerGuard,hg,e,pre',A,B,cont₁,cont₂,run] using
          congrArg (fun z : List (Action C O)×(Bool⊕Action C O)=>(e::z.1,z.2)) hBind
    · simpa only [annotatedTimedBatch,hv,if_false] using
        ih pre (by simpa only [annotatedTimedBatch,hv,if_false] using hAll)

set_option maxHeartbeats 2500000 in
theorem guardedTimed_congr_at_entered_callers
    (cat₁ cat₂ : C→List O) (next : O→C)
    (get : O→V) (guard : List (Action C O)→Action C O→Bool)
    (k : ℕ) (c : C) (t : V) (pre : List (Action C O))
    (hC : cat₁ c=cat₂ c)
    (hSafe : ∀ d o,Action.invoke d o∈((annotatedTimed cat₁ next k c t).stopAtMarkerGuard guard pre |>.run get).1 →
      cat₁ (next o)=cat₂ (next o)) :
    ((annotatedTimed cat₁ next k c t).stopAtMarkerGuard guard pre).run get =
      ((annotatedTimed cat₂ next k c t).stopAtMarkerGuard guard pre).run get := by
  induction k generalizing c t pre with
  | zero => rfl
  | succ k ih =>
    let read := readRecorded (V:=V) (Action.read c) (cat₁ c)
    let fᵢ (cat : C→List O) (xs : List (O×V)) :=
      annotatedTimedBatch (fun o v=>annotatedTimed cat next k (next o) v) c t
        (xs.mergeSort (fun a b=>decide (a.2≤b.2)))
    let res := (read.stopAtMarkerGuard guard pre).run get
    unfold annotatedTimed
    rw [←hC]
    change (((read.bind (fᵢ cat₁)).stopAtMarkerGuard guard pre).run get) =
      (((read.bind (fᵢ cat₂)).stopAtMarkerGuard guard pre).run get)
    rw [markerGuard_bind_run,markerGuard_bind_run]
    cases he : res.2 with
    | inr _ => simp only [show (run get (stopAtMarkerGuard guard pre read)).2 = _ from he]
    | inl a =>
      have he' : (run get (stopAtMarkerGuard guard pre read)).2=.inl a := he
      have hB : ∀ d o,Action.invoke d o∈((fᵢ cat₁ a).stopAtMarkerGuard guard (pre++res.1) |>.run get).1 →
          cat₁ (next o)=cat₂ (next o) := by
        intro d o ho
        apply hSafe d o
        change _∈(((read.bind (fᵢ cat₁)).stopAtMarkerGuard guard pre).run get).1
        rw [markerGuard_bind_run]
        simp only [he']
        exact List.mem_append_right _ ho
      have hEq := guardedTimedBatch_congr_at_entered_children
        (fun o v=>annotatedTimed cat₁ next k (next o) v)
        (fun o v=>annotatedTimed cat₂ next k (next o) v) get guard
        (fun o=>cat₁ (next o)=cat₂ (next o))
        (fun o v pre' h₀ h₁=>ih (next o) v pre' h₀ h₁) c t
        (a.mergeSort (fun u v=>decide (u.2≤v.2))) (pre++res.1) hB
      change ((fᵢ cat₁ a).stopAtMarkerGuard guard (pre++res.1)).run get =
        ((fᵢ cat₂ a).stopAtMarkerGuard guard (pre++res.1)).run get at hEq
      simp only [he']
      exact congrArg (fun z : List (Action C O)×(Bool⊕Action C O)=>(res.1++z.1,z.2)) hEq

end JSP960.TrueFourCycle


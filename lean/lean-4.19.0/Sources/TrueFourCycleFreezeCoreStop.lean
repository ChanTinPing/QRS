module

public import TrueFourCycleAnnotatedFrozen
public import TrueFourCycleFiniteOwnedConeGeometry
@[expose] public section

/-! Presetting named core clocks preserves the exact first-alias event. This
requires the canonical shared core owner, and is false for arbitrary pinned
physical resources with two private owners. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead MeasureTheory
variable {Q K V E A : Type*}

def ValidReads (valid : Q→Prop) : AnnotatedProgram Q V E A→Prop
  | .stop _ => True
  | .emit _ P => ValidReads valid P
  | .ask q _ P => valid q ∧ ∀ v, ValidReads valid (P v)

theorem validReads_relabel {O : Type*} (valid : Q→Prop)
    (key : O→Q) (hkey : ∀ o,valid (key o)) (P : AnnotatedProgram O V E A) :
    ValidReads valid (P.relabel key) := by
  induction P with
  | stop a => trivial
  | emit e P ih => exact ih
  | ask q e P ih => exact ⟨hkey q,ih⟩

theorem ValidReads.bind {B : Type*} {valid : Q→Prop}
    {P : AnnotatedProgram Q V E A} (K : A→AnnotatedProgram Q V E B)
    (hP : ValidReads valid P) (hK : ∀ a,ValidReads valid (K a)) :
    ValidReads valid (P.bind K) := by
  induction P with
  | stop a => exact hK a
  | emit e P ih => exact ih hP
  | ask q e P ih => exact ⟨hP.1,fun v => ih v (hP.2 v)⟩

theorem freeze_stopWithMarkers_run_of_valid
    [DecidableEq Q] [DecidableEq K] (kind : Q→K) (pins : K→Option V) (get : Q→V)
    (valid : Q→Prop) (P : AnnotatedProgram Q V E A) (hP : ValidReads valid P)
    (hPin : ∀ r q, valid r → valid q → kind r=kind q → pins (kind q)≠none → r=q)
    (s t : SeenMarkers Q K E)
    (hS : ∀ j q e, s j=some (q,e) → kind q=j ∧ valid q)
    (hT : ∀ j, pins j=none → t j=s j) :
    ((P.freezeAnnotated (pins∘kind)).stopWithMarkers kind t).run get =
      (P.stopWithMarkers kind s).run (frozenGet (pins∘kind) get) := by
  induction P generalizing s t with
  | stop a => rfl
  | emit e P ih =>
    simp only [freezeAnnotated,stopWithMarkers,run,ih hP s t hS hT]
  | ask q e P ih =>
    have hq := hP.1
    have hNext := hP.2
    have hS' (j : K) (r : Q) (d : E)
        (h : rememberMarker s (kind q) q e j=some (r,d)) : kind r=j ∧ valid r := by
      by_cases hj : j=kind q
      · have hr : q=r := congrArg Prod.fst (Option.some.inj (by simpa only [rememberMarker,hj,ite_true] using h : some (q,e)=some (r,d)))
        exact ⟨hr ▸ hj.symm,hr ▸ hq⟩
      · exact hS j r d (by simpa only [rememberMarker,hj,ite_false] using h)
    cases hClock : pins (kind q) with
    | none =>
      have hTq := hT (kind q) hClock
      cases hs : s (kind q) with
      | none =>
        have ht := hTq.trans hs
        have hT' (j : K) (hj : pins j=none) :
            rememberMarker t (kind q) q e j=rememberMarker s (kind q) q e j := by
          simp only [rememberMarker,hT j hj]
        simp only [freezeAnnotated,Function.comp_apply,hClock,stopWithMarkers,hs,ht,run,
          frozenGet,Option.getD_none,ih (get q) (hNext _) _ _ hS' hT']
      | some re =>
        obtain ⟨r,d⟩ := re
        have ht := hTq.trans hs
        by_cases hr : r=q <;>
          simp only [freezeAnnotated,Function.comp_apply,hClock,stopWithMarkers,hs,ht,hr,
            ite_true,ite_false,run,frozenGet,Option.getD_none,ih (get q) (hNext _) s t hS hT]
    | some v =>
      have hNP : pins (kind q)≠none := by simp [hClock]
      cases hs : s (kind q) with
      | none =>
        have hT' (j : K) (hj : pins j=none) :
            t j=rememberMarker s (kind q) q e j := by
          have hne : j≠kind q := fun h => hNP (h ▸ hj)
          simp only [rememberMarker,hne,ite_false,hT j hj]
        simp only [freezeAnnotated,Function.comp_apply,hClock,stopWithMarkers,hs,run,
          frozenGet,Option.getD_some,ih v (hNext v) _ _ hS' hT']
      | some re =>
        obtain ⟨r,d⟩ := re
        obtain ⟨hk,hR⟩ := hS (kind q) r d hs
        have hr := hPin r q hR hq hk hNP
        simp only [freezeAnnotated,Function.comp_apply,hClock,stopWithMarkers,hs,hr,ite_true,run,
          frozenGet,Option.getD_some,ih v (hNext v) s t hS hT]

theorem freeze_first_alias_unchanged [DecidableEq Q] [DecidableEq K]
    (kind : Q→K) (pins : K→Option V) (get : Q→V)
    (valid : Q→Prop) (P : AnnotatedProgram Q V E A) (hP : ValidReads valid P)
    (hPin : ∀ r q, valid r → valid q → kind r=kind q → pins (kind q)≠none → r=q) :
    ((P.freezeAnnotated (pins∘kind)).stopWithMarkers kind (fun _=>none)).run get =
      (P.stopWithMarkers kind (fun _=>none)).run (frozenGet (pins∘kind) get) :=
  freeze_stopWithMarkers_run_of_valid kind pins get valid P hP hPin _ _ (by simp) (by simp)

end JSP960.TrueFourCycle.AnnotatedProgram


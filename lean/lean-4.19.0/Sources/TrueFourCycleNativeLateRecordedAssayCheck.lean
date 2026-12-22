module

public import TrueFourCycleNativeLateCheckedDensity
@[expose] public section

/-! Effective tests inside a checked old cell can be implemented
by replaying the assay with an arbitrary default for missing
coordinates and requiring that none of its actual asks used that
default. This test is measurable and agrees with the original
assay on every completion of the observed clock data. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.FirstRead MeasureTheory Set
open scoped List
noncomputable section

variable {Q O C : Type*} [DecidableEq Q]

def recordedClock : List (Q×ℝ)→Q→ℝ
  | [],_ => 0
  | (q,v)::qs,k => if q=k then v else recordedClock qs k

theorem recordedClock_eq_of_mem (L : List Q) (x : Q→ℝ) (q : Q) (h : q∈L) :
    recordedClock (L.map (fun p=>(p,x p))) q=x q := by
  induction L with
  | nil => simp at h
  | cons a tail ih =>
    by_cases he : a=q
    · simp [recordedClock,he]
    · have hTail : q∈tail := (List.mem_cons.mp h).resolve_left (Ne.symm he)
      simpa only [List.map_cons,recordedClock,he,ite_false] using ih hTail

theorem measurable_recordedClock_on_fixed_word (L : List Q) (p : Q) :
    Measurable (fun x : Q→ℝ=>recordedClock (L.map (fun q=>(q,x q))) p) := by
  induction L with
  | nil => exact measurable_const
  | cons q L ih =>
    by_cases h : q=p
    · simpa only [List.map_cons,recordedClock,h,ite_true] using
        (measurable_pi_apply p : Measurable (fun x : Q→ℝ=>x p))
    · simpa only [List.map_cons,recordedClock,h,ite_false] using ih

def capturedAssayCheck (cat : C→List O) (next : O→C) (k : ℕ) (c : C)
    (key : O→Q) (mark : Q) (old : List (Action C O)) (R : List (Q×ℝ)) : Prop :=
  mark∈R.map Prod.fst ∧
    let A := timed (recordedClock R∘key) cat next k c (recordedClock R mark)
    A.1⊆old ∧ A.2=true ∧ ∀ d a,Action.read d a∈A.1→key a∈R.map Prod.fst

theorem captured_assay_checked_exactly_if_readable_positive
    (cat : C→List O) (next : O→C) (k : ℕ) (c : C)
    (key : O→Q) (mark : Q) (old : List (Action C O)) (L : List Q) (x : Q→ℝ) :
    capturedAssayCheck cat next k c key mark old (L.map (fun p=>(p,x p))) ↔
      mark∈L ∧ (let A := timed (x∘key) cat next k c (x mark);
        A.1⊆old ∧ A.2=true ∧ ∀ d a,Action.read d a∈A.1→key a∈L) := by
  let z := recordedClock (L.map (fun p=>(p,x p)))
  unfold capturedAssayCheck
  simp only [List.map_map,Function.comp_def,List.map_id']
  change (mark∈L ∧ _) ↔ (mark∈L ∧ _)
  refine and_congr_right (fun hm=>?_ )
  change _ ↔
    (timed (fun a=>x (key a)) cat next k c (x mark)).1⊆old ∧
      (timed (fun a=>x (key a)) cat next k c (x mark)).2=true ∧
      ∀ d a,Action.read d a∈(timed (fun a=>x (key a)) cat next k c (x mark)).1→key a∈L
  have hMark : z mark=x mark := recordedClock_eq_of_mem L x mark hm
  let A := timed (z∘key) cat next k c (z mark)
  let B := timed (x∘key) cat next k c (x mark)
  change (A.1⊆old ∧ A.2=true ∧ ∀ d a,Action.read d a∈A.1→key a∈L) ↔
    (B.1⊆old ∧ B.2=true ∧ ∀ d a,Action.read d a∈B.1→key a∈L)
  constructor
  · intro h
    have he : A=B := by
      unfold A B
      rw [hMark]
      apply timed_full_run_congr_on_actual_read_actions
      intro d a ha
      exact recordedClock_eq_of_mem L x _ (h.2.2 d a (by simpa only [A,hMark] using ha))
    exact he ▸ h
  · intro h
    have he : B=A := by
      unfold B A
      rw [hMark]
      apply timed_full_run_congr_on_actual_read_actions
      intro d a ha
      exact (recordedClock_eq_of_mem L x _ (h.2.2 d a ha)).symm
    exact he ▸ h

theorem capturedAssayCheck_measurable_on_fixed_word [Fintype O] [Countable C]
    (cat : C→List O) (next : O→C) (k : ℕ) (c : C)
    (key : O→Q) (mark : Q) (old : List (Action C O)) (L : List Q) :
    MeasurableSet {x : Q→ℝ | capturedAssayCheck cat next k c key mark old (L.map (fun p=>(p,x p)))} := by
  classical
  let get := fun (x : Q→ℝ) a=>recordedClock (L.map (fun p=>(p,x p))) (key a)
  let t := fun (x : Q→ℝ)=>recordedClock (L.map (fun p=>(p,x p))) mark
  have hF := timed_fibers get (fun a=>measurable_recordedClock_on_fixed_word L (key a))
    cat next k c t (measurable_recordedClock_on_fixed_word L mark)
  have H := hF.event (fun z=>mark∈L ∧ z.1⊆old ∧ z.2=true ∧ ∀ d a,Action.read d a∈z.1→key a∈L)
  convert H using 1
  ext x
  simp only [Set.mem_ofPred_eq,capturedAssayCheck,List.map_map,Function.comp_def,List.map_id',get,t]

end
end JSP960.TrueFourCycle

module

public import SATEnergyActualProposalMeasure
public import SATEnergyMeasuredTieBudget
@[expose] public section

/-!
# Read the actual finite clock status on each isolated labeled half

This is the record used in the genuine three-branch tie estimate.
A hard-false record is exactly the old upward warning. A soft record
has its actual first clock, with 'none' reserved for failure to adopt
by the horizon. No scalar field is read by this classification.
-/
noncomputable section
open scoped Classical
open MeasureTheory
namespace Response.SATModel.EnergyBridge

theorem halfClockRestriction_measurable (i : Fin 3) :
    Measurable (fun w => halfClockRestriction w i) := by
  have hBare : Measurable (fun w : RootClockWorld => tripleBareAt w.1.1 i) :=
    (tripleBareAt_measurable i).comp (measurable_fst.comp measurable_fst)
  have hMarked : Measurable (fun w : RootClockWorld => tripleMarkAt w.1.2 i) :=
    (tripleMarkAt_measurable i).comp (measurable_snd.comp measurable_fst)
  have hRows : Measurable (fun w : RootClockWorld => fun a t => w.2.1 (i,a) t) :=
    Measurable.of_eval (fun a => (measurable_pi_apply (i,a)).comp (measurable_fst.comp measurable_snd))
  have hFallback : Measurable (fun w : RootClockWorld => fun a => w.2.2 (i,a)) :=
    Measurable.of_eval (fun a => (measurable_pi_apply (i,a)).comp (measurable_snd.comp measurable_snd))
  exact hBare.prodMk (hMarked.prodMk (hRows.prodMk hFallback))

theorem isolateClockHalf_measurable (i : Fin 3) : Measurable (isolateClockHalf i) := by
  have hb (j : Fin 3) : Measurable (fun x : HalfClockWorld => if j=i then x.1 else phantomWindow) := by
    by_cases h : j=i
    · simpa [h] using (measurable_fst : Measurable (Prod.fst : HalfClockWorld → WholeHalf))
    · simp [h]
  have hm (j : Fin 3) : Measurable (fun x : HalfClockWorld => if j=i then x.2.1 else dummyMarkedHalf) := by
    by_cases h : j=i
    · simpa [h,Function.comp_def] using
        (measurable_fst.comp (measurable_snd : Measurable (Prod.snd : HalfClockWorld → _)))
    · simp [h]
  have hr (v : PhysicalRootVariable) :
      Measurable (fun x : HalfClockWorld => fun r => if v.1=i then x.2.2.1 v.2 r else (none,false)) := by
    by_cases h : v.1=i
    · have he : Measurable (fun x : HalfClockWorld => x.2.2.1 v.2) :=
        (measurable_pi_apply v.2).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
      simpa [h] using he
    · simp [h]
  have hf (v : PhysicalRootVariable) :
      Measurable (fun x : HalfClockWorld => if v.1=i then x.2.2.2 v.2 else false) := by
    by_cases h : v.1=i
    · have he : Measurable (fun x : HalfClockWorld => x.2.2.2 v.2) :=
        (measurable_pi_apply v.2).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      simpa [h] using he
    · simp [h]
  exact ((hb 0).prodMk ((hb 1).prodMk (hb 2)) |>.prodMk
    ((hm 0).prodMk ((hm 1).prodMk (hm 2)))).prodMk
      ((Measurable.of_eval hr).prodMk (Measurable.of_eval hf))

theorem isolatedClock_measurable (i : Fin 3) (L : ℕ) : Measurable (isolatedClock i L) :=
  (firstClock_measurable _ L (trueCavityReq_measurable _ (actualClockHistory_measurable L) none i)).comp
    (isolateClockHalf_measurable i)

def isolatedHard (i : Fin 3) (x : HalfClockWorld) : Option Bool :=
  sceneHardMark (isolateClockHalf i x).1 (i,[])

theorem isolatedHard_measurable (i : Fin 3) : Measurable (isolatedHard i) :=
  (sceneHardMark_measurable (i,[])).comp (measurable_fst.comp (isolateClockHalf_measurable i))

def isolatedStatus (i : Fin 3) (L : ℕ) (x : HalfClockWorld) : ClockStatus (Fin L) :=
  match isolatedHard i x with
  | some b => Sum.inl b
  | none => if h : isolatedClock i L x < L then Sum.inr (some ⟨_,h⟩) else Sum.inr none

instance (L : ℕ) : MeasurableSpace (ClockStatus (Fin L)) := ⊤

instance (L : ℕ) : DiscreteMeasurableSpace (ClockStatus (Fin L)) := ⟨fun _ => trivial⟩

theorem isolatedStatus_measurable (i : Fin 3) (L : ℕ) : Measurable (isolatedStatus i L) := by
  let f : Option Bool × ℕ → ClockStatus (Fin L) := fun q =>
    match q.1 with
    | some b => Sum.inl b
    | none => if h : q.2 < L then Sum.inr (some ⟨_,h⟩) else Sum.inr none
  have hf : Measurable f := measurable_of_countable _
  exact hf.comp ((isolatedHard_measurable i).prodMk (isolatedClock_measurable i L))

theorem isolatedHard_false (i : Fin 3) (x : HalfClockWorld) :
    isolatedHard i x = some false ↔ rootWarning x.2.1 = true := by
  unfold isolatedHard
  rw [scene_falseMark_iff,isolateClockHalf_marked,ite_eq_left rfl]
  rfl

theorem isolatedStatus_fault (i : Fin 3) (L : ℕ) (x : HalfClockWorld) :
    isolatedStatus i L x = .inl false ↔ rootWarning x.2.1 = true := by
  rw [← isolatedHard_false i x]
  unfold isolatedStatus
  cases h : isolatedHard i x with
  | none => split_ifs <;> simp
  | some b => simp

theorem isolatedStatus_never (i : Fin 3) (L : ℕ) (x : HalfClockWorld)
    (h : isolatedStatus i L x = .inr none) :
    isolatedHard i x = none ∧ ∀ t<L,(x.2.2.1 [] t).1 = none := by
  have hh : isolatedHard i x = none := by
    cases hM : isolatedHard i x
    · rfl
    · simp [isolatedStatus,hM] at h
  have ht : isolatedClock i L x = L := by
    have hle : isolatedClock i L x ≤ L := firstClock_le _ _
    by_contra he
    have hl := lt_of_le_of_ne hle he
    simp [isolatedStatus,hh,hl] at h
  refine ⟨hh,fun t htl => ?_⟩
  cases ho : (x.2.2.1 [] t).1 with
  | none => rfl
  | some b =>
    let z := isolateClockHalf i x
    have hw : trueProposal z (i,[]) t b := by
      unfold trueProposal z isolateClockHalf
      simpa only [ite_true] using ho
    have hreq : trueCavityReq z (actualClockHistory z L) none i t b := by
      exact Or.inl (by cases b <;> simpa [namedRootPort,frameBit] using hw)
    have hf : HasRequest (trueCavityReq z (actualClockHistory z L) none i) t := by
      cases b
      · exact Or.inl hreq
      · exact Or.inr hreq
    have hhClock : isolatedClock i L x ≤ t := firstClock_le_round htl hf
    rw [ht] at hhClock
    exact (not_le_of_gt htl hhClock).elim

#print axioms isolatedStatus_measurable
#print axioms isolatedStatus_fault
#print axioms isolatedStatus_never
end Response.SATModel.EnergyBridge
module

public import CriticalQueryOrdinalLateReflection
public import CriticalQueryActualCappedLiftTV
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section

def literalReferenceRemaining {W : ℕ} (r : ℕ) (h : List (IntegerAction W)) : Option ℕ :=
  if (ordinalFromCounts h).queue=[] then none else some (r-(ordinalFromCounts h).known)

theorem literal_reference_support_good {W : ℕ} (r C : ℕ) (p : ℝ)
    (hp : 0<p) (hp1 : p<1) (h : List (IntegerAction W)) (a : IntegerAction W)
    (ha : 0<(cappedIntegerReference p hp hp1 C (literalReferenceRemaining r) h).mass a) :
    ordinalCountActionGood (ordinalFromCounts h) C a := by
  classical
  by_cases hEmpty : (ordinalFromCounts h).queue=[]
  · have he : a=none := by
      by_contra hNe
      simp only [cappedIntegerReference,literalReferenceRemaining,ite_eq_left hEmpty] at ha
      change 0<∑ x : PUnit.{1}, if (none : IntegerAction W)=a then _ else 0 at ha
      have hn : (none : IntegerAction W)≠a := fun he=>hNe he.symm
      simp [hn] at ha
    exact he ▸ hEmpty
  · simp only [cappedIntegerReference,literalReferenceRemaining,ite_eq_right hEmpty] at ha
    obtain ⟨k,rfl,hk⟩:=bounded_iid_births_support p hp.le hp1.le _ W C _ a ha
    exact ⟨hEmpty,hk⟩

theorem literal_reference_good_full_script {W : ℕ} (r C : ℕ) (p : ℝ)
    (hp : 0<p) (hp1 : p<1) (n : ℕ) (h : List (IntegerAction W)) (a : Path (IntegerAction W) n)
    (ha : 0<(pathLaw (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r)) h n).mass a) :
    ordinalCountScriptGood C n h a := by
  let K : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 C (literalReferenceRemaining r)
  induction n generalizing h with
  | zero => exact True.intro
  | succ n ih =>
    change 0<(K h).mass a.1*(pathLaw K (a.1::h) n).mass a.2 at ha
    have hP := pos_of_mul_pos_left ha ((pathLaw K (a.1::h) n).nonneg _)
    exact ⟨literal_reference_support_good r C p hp hp1 h a.1 hP,
      ih (a.1::h) a.2 (pos_of_mul_pos_right ha ((K h).nonneg _))⟩

theorem literal_reference_remaining_matches_actual_quota {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (r : ℕ)
    (hAl : physicalCountOrdinalAligned G T W d h)
    (hQuota : (orderedFineCursor G T W h).quota=r-(ordinalFromCounts (h.map Prod.fst)).known)
    (hCurrent : (orderedFineCursor G T W h).state.queue.current=[]→
      (orderedFineCursor G T W h).state.queue.next=[]) :
    literalReferenceRemaining r (h.map Prod.fst)=
      if (orderedFineCursor G T W h).state.queue.current=[] then none else
        some (orderedFineCursor G T W h).quota := by
  let A := ordinalFromCounts (h.map Prod.fst)
  let C := orderedFineCursor G T W h
  have hEmpty : A.queue=[]↔C.state.queue.current=[] := by
    constructor
    · intro hh
      have h0 := hAl.2
      change A.queue.map (fun i=>(chronologicalOrderedBirths h).getD i d)=active C.state.queue at h0
      rw [hh,List.map_nil,active] at h0
      exact (List.append_eq_nil_iff.mp h0.symm).1
    · intro hh
      have h0 := hAl.2
      change A.queue.map (fun i=>(chronologicalOrderedBirths h).getD i d)=active C.state.queue at h0
      rw [active,hh,hCurrent hh] at h0
      simpa using h0
  simp only [literalReferenceRemaining]
  change (if A.queue=[] then none else some (r-A.known))=
    (if C.state.queue.current=[] then none else some C.quota)
  by_cases h : A.queue=[]
  · rw [ite_eq_left h,ite_eq_left (hEmpty.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun hh=>h (hEmpty.mpr hh)),hQuota]

#print axioms literal_reference_good_full_script
end
end JSP960.CriticalQuery.FixedSample

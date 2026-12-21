module

public import CriticalQueryTrueResidualSimplePathsNativeDriver
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L : ℕ} {A : Type*}
local instance : DecidableEq (Address (Fin 3) g os L) := Classical.decEq _

local instance (O : Type*) : DecidableEq (Event O) := Classical.decEq _
local instance (r m : ℕ) : DecidableEq (P3DriverRecord g os L r m) := Classical.decEq _

def p3DriverEffectiveHistory {R m : ℕ} (cap : ℕ) (h : List (A×P3DriverRecord g os L R m)) :
    List (A×P3DriverRecord g os L R m) := by
  classical
  exact if h.length<R ∧ P3DriverGoodHistory cap h then h else []

theorem p3_driver_effective_history_valid {R m : ℕ} (cap : ℕ)
    (h : List (A×P3DriverRecord g os L R m)) :
    P3DriverGoodHistory cap (p3DriverEffectiveHistory cap h) ∧
      (p3DriverEffectiveHistory cap h).length≤R := by
  classical
  unfold p3DriverEffectiveHistory
  split
  · rename_i hh
    exact ⟨hh.2,hh.1.le⟩
  · simp [P3DriverGoodHistory]

def p3DriverPrivate {R m : ℕ} (live : A→Prop) [DecidablePred live]
    (c : A→List (Call (Fin 3) g os L)) (fuel J M : ℕ)
    (h : List (A×P3DriverRecord g os L R m)) (a : A) :
    FiniteLaw (P3DriverRecord g os L R m) := by
  classical
  let h' := p3DriverEffectiveHistory ((J+3)*(2*M)) h
  exact mapLaw (gridLaw (E:=P3DriverEvent g os L R) m) (fun z=>
    degreePackedRecord p3DriverKey id (degreeTaggedCap J) z
      (p3DriverProgram live c fuel h' a) (p3DriverHistoryKeys h'))

theorem p3_driver_trials_preserve_history {R m : ℕ}
    (hw : ∀ a∈os.toFinset,Eligible g a) (live : A→Prop) [DecidablePred live]
    (c : A→List (Call (Fin 3) g os L)) (fuel J M : ℕ)
    (hc : ∀ a,live a→(∀ r∈c a,Regular (physicalCall r)) ∧
      (∀ r∈c a,fuel+r.history.back.length≤L+1) ∧ (c a).Pairwise (fun r s=>r.root≠s.root) ∧ (c a).length≤3)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (h : List (A×P3DriverRecord g os L R m)) (z : P3DriverKey g os L R→Fin (m+1))
    (xs : List A) (hg : P3DriverGoodHistory ((J+3)*(2*M)) h) :
    P3DriverGoodHistory ((J+3)*(2*M))
      ((degreeTrials (p3DriverRun live c fuel J) z h xs).reverse++h) := by
  induction xs generalizing h with
  | nil => simpa [degreeTrials] using hg
  | cons x xs ih =>
    let h' := (x,p3DriverRun live c fuel J h x z)::h
    have hg' := p3_driver_appends_valid hw live c fuel J M hc hM h x z hg
    have hm := ih h' hg'
    simpa only [degreeTrials,List.reverse_cons,List.append_assoc,List.singleton_append,h'] using hm

theorem p3_driver_native_path_law {R m : ℕ} [Fintype A] [DecidableEq A]
    (hw : ∀ a∈os.toFinset,Eligible g a) (live : A→Prop) [DecidablePred live]
    (c : A→List (Call (Fin 3) g os L)) (fuel J M : ℕ)
    (hc : ∀ a,live a→(∀ r∈c a,Regular (physicalCall r)) ∧
      (∀ r∈c a,fuel+r.history.back.length≤L+1) ∧ (c a).Pairwise (fun r s=>r.root≠s.root) ∧ (c a).length≤3)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (S : FiniteLaw A) :
    let P := gridLaw (E:=P3DriverKey g os L R) m
    mapLaw (terminalSeedWitnessLaw P S R)
      (fun y=>degreePathAudit (p3DriverRun live c fuel J) y.1 R [] y.2)=
      pathLaw (fun h=>join S (p3DriverPrivate live c fuel J M h)) [] R := by
  classical
  dsimp only
  apply degree_actual_bounded_shared_path_law
  intro obs a b hL
  let P := gridLaw (E:=P3DriverKey g os L R) m
  let run := p3DriverRun (R:=R) (m:=m) live c fuel J
  let X := degreeFitsHistory run [] obs
  have hh (z : P3DriverKey g os L R→Fin (m+1)) (hz : X z) :
      P3DriverGoodHistory ((J+3)*(2*M)) obs.reverse := by
    have h' := p3_driver_trials_preserve_history (R:=R) (m:=m) hw live c fuel J M hc hM [] z
      (obs.map Prod.fst) (by simp [P3DriverGoodHistory])
    change degreeTrials run z [] (obs.map Prod.fst)=obs at hz
    simpa only [run,hz,List.append_nil] using h'
  by_cases hG : P3DriverGoodHistory ((J+3)*(2*M)) obs.reverse
  · have hOld (o : P3DriverEvent g os L R) :
        p3DriverKey o∈degreeReadTrialKeys
          (fun _ _ v=>degreeObservedRecordKeys p3DriverKey (degreeDropLogBound v)) [] obs→
        p3DriverKey o∈p3DriverHistoryKeys obs.reverse := by
      rw [p3_driver_key_history_map]
      exact id
    have h := degree_packed_next_record_atom (fun _ : P3DriverKey g os L R=>uniformFinite (Fin (m+1)))
      (fun _ : A=>p3DriverKey) (fun _ _=>degreeTaggedCap J)
      (p3DriverProgram live c fuel) (fun h _=>p3DriverHistoryKeys h) obs a b hOld
    have hf : p3DriverEffectiveHistory ((J+3)*(2*M)) obs.reverse=obs.reverse := by
      simp [p3DriverEffectiveHistory,List.length_reverse,hL,hG]
    have hEq : (p3DriverPrivate live c fuel J M obs.reverse a).mass b =
        probability (gridLaw (E:=P3DriverEvent g os L R) m) (fun x=>
          degreePackedRecord p3DriverKey id (degreeTaggedCap J) x
            (p3DriverProgram live c fuel obs.reverse a) (p3DriverHistoryKeys obs.reverse)=b) := by
      rw [←reference_event_atom]
      unfold p3DriverPrivate
      rw [hf,reference_event_mapLaw]
      rfl
    rw [hEq]
    exact h
  · have hFalse : X=(fun _=>False) := funext (fun z=>propext ⟨fun hz=>hG (hh z hz),False.elim⟩)
    have hFalse' : degreeFitsHistory run [] (obs++[(a,b)])=(fun _=>False) := by
      funext z
      apply propext
      rw [degree_fits_history_append]
      simp [X,hFalse]
    change probability P (degreeFitsHistory run [] (obs++[(a,b)]))=probability P X*_
    rw [hFalse,hFalse']
    simp [probability_const]

#print axioms p3_driver_native_path_law
end
end JSP960.TerminalDegreeAdaptive.ManySpines


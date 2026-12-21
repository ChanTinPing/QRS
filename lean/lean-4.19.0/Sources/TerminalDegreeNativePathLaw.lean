module

public import TerminalDegreeNativeDriver
@[expose] public section

/-! The finite shared board and the repeated private conditional kernel
give exactly the same law on the actually observable packed path.
Off-path histories can use an empty scout history for calibration. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L : ℕ} {A : Type*}
local instance : DecidableEq (Address Unit g os L) := Classical.decEq _

def degreeEventEquiv (O : Type*) : Event O ≃ O⊕O where
  toFun
    | .read a=>.inl a
    | .enter a=>.inr a
  invFun
    | .inl a=>.read a
    | .inr a=>.enter a
  left_inv := by intro a; cases a <;> rfl
  right_inv := by intro a; cases a <;> rfl

instance (O : Type*) [Fintype O] : Fintype (Event O) :=
  Fintype.ofEquiv _ (degreeEventEquiv O).symm

local instance (O : Type*) : DecidableEq (Event O) := Classical.decEq _
local instance (r m : ℕ) : DecidableEq (DegreeDriverRecord g os L r m) := Classical.decEq _

def degreeDriverEffectiveHistory {R m : ℕ} (cap : ℕ) (h : List (A×DegreeDriverRecord g os L R m)) :
    List (A×DegreeDriverRecord g os L R m) := by
  classical
  exact if h.length<R ∧ DegreeDriverGoodHistory cap h then h else []

theorem degree_driver_effective_history_valid {R m : ℕ} (cap : ℕ)
    (h : List (A×DegreeDriverRecord g os L R m)) :
    DegreeDriverGoodHistory cap (degreeDriverEffectiveHistory cap h) ∧
      (degreeDriverEffectiveHistory cap h).length≤R := by
  classical
  unfold degreeDriverEffectiveHistory
  split
  · rename_i hh
    exact ⟨hh.2,hh.1.le⟩
  · simp [DegreeDriverGoodHistory]

def degreeDriverPrivate {R m : ℕ} (live : A→Prop) [DecidablePred live]
    (c : A→Call Unit g os L) (fuel J M : ℕ)
    (h : List (A×DegreeDriverRecord g os L R m)) (a : A) :
    FiniteLaw (DegreeDriverRecord g os L R m) := by
  classical
  let h' := degreeDriverEffectiveHistory ((J+1)*(2*M)) h
  exact mapLaw (gridLaw (E:=DegreeDriverEvent g os L R) m) (fun z=>
    degreePackedRecord degreeDriverKey id (degreeTaggedCap J) z
      (degreeDriverProgram live c fuel h' a) (degreeDriverHistoryKeys h'))

theorem degree_driver_trials_preserve_history {R m : ℕ}
    (hw : ∀ a∈os.toFinset,Eligible g a) (live : A→Prop) [DecidablePred live]
    (c : A→Call Unit g os L) (fuel J M : ℕ)
    (hc : ∀ a,live a→Regular (physicalCall (c a)) ∧ fuel+(c a).history.back.length≤L+1)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (h : List (A×DegreeDriverRecord g os L R m)) (z : DegreeDriverKey g os L R→Fin (m+1))
    (xs : List A) (hg : DegreeDriverGoodHistory ((J+1)*(2*M)) h) :
    DegreeDriverGoodHistory ((J+1)*(2*M))
      ((degreeTrials (degreeDriverRun live c fuel J) z h xs).reverse++h) := by
  induction xs generalizing h with
  | nil => simpa [degreeTrials] using hg
  | cons x xs ih =>
    let h' := (x,degreeDriverRun live c fuel J h x z)::h
    have hg' := degree_driver_appends_valid hw live c fuel J M hc hM h x z hg
    have hm := ih h' hg'
    simpa only [degreeTrials,List.reverse_cons,List.append_assoc,List.singleton_append,h'] using hm

theorem degree_driver_native_path_law {R m : ℕ} [Fintype A] [DecidableEq A]
    (hw : ∀ a∈os.toFinset,Eligible g a) (live : A→Prop) [DecidablePred live]
    (c : A→Call Unit g os L) (fuel J M : ℕ)
    (hc : ∀ a,live a→Regular (physicalCall (c a)) ∧ fuel+(c a).history.back.length≤L+1)
    (hM : ∀ e : HostEdge g,((physicalCatalog g os.toFinset hw).offers e).card≤M)
    (S : FiniteLaw A) :
    let P := gridLaw (E:=DegreeDriverKey g os L R) m
    mapLaw (terminalSeedWitnessLaw P S R)
      (fun y=>degreePathAudit (degreeDriverRun live c fuel J) y.1 R [] y.2)=
      pathLaw (fun h=>join S (degreeDriverPrivate live c fuel J M h)) [] R := by
  classical
  dsimp only
  apply degree_actual_bounded_shared_path_law
  intro obs a b hL
  let P := gridLaw (E:=DegreeDriverKey g os L R) m
  let run := degreeDriverRun (R:=R) (m:=m) live c fuel J
  let X := degreeFitsHistory run [] obs
  have hh (z : DegreeDriverKey g os L R→Fin (m+1)) (hz : X z) :
      DegreeDriverGoodHistory ((J+1)*(2*M)) obs.reverse := by
    have h' := degree_driver_trials_preserve_history (R:=R) (m:=m) hw live c fuel J M hc hM [] z
      (obs.map Prod.fst) (by simp [DegreeDriverGoodHistory])
    change degreeTrials run z [] (obs.map Prod.fst)=obs at hz
    simpa only [run,hz,List.append_nil] using h'
  by_cases hG : DegreeDriverGoodHistory ((J+1)*(2*M)) obs.reverse
  · have hOld (o : DegreeDriverEvent g os L R) :
        degreeDriverKey o∈degreeReadTrialKeys
          (fun _ _ v=>degreeObservedRecordKeys degreeDriverKey (degreeDropLogBound v)) [] obs→
        degreeDriverKey o∈degreeDriverHistoryKeys obs.reverse := by
      rw [degree_driver_key_history_map]
      exact id
    have h := degree_packed_next_record_atom (fun _ : DegreeDriverKey g os L R=>uniformFinite (Fin (m+1)))
      (fun _ : A=>degreeDriverKey) (fun _ _=>degreeTaggedCap J)
      (degreeDriverProgram live c fuel) (fun h _=>degreeDriverHistoryKeys h) obs a b hOld
    have hf : degreeDriverEffectiveHistory ((J+1)*(2*M)) obs.reverse=obs.reverse := by
      simp [degreeDriverEffectiveHistory,List.length_reverse,hL,hG]
    have hEq : (degreeDriverPrivate live c fuel J M obs.reverse a).mass b =
        probability (gridLaw (E:=DegreeDriverEvent g os L R) m) (fun x=>
          degreePackedRecord degreeDriverKey id (degreeTaggedCap J) x
            (degreeDriverProgram live c fuel obs.reverse a) (degreeDriverHistoryKeys obs.reverse)=b) := by
      rw [←reference_event_atom]
      unfold degreeDriverPrivate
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

#print axioms degree_driver_native_path_law
end
end JSP960.TerminalDegreeAdaptive

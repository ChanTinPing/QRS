module

public import BookJointSurvivalZeroAssembly
public import BookSingleSurvivalPriorCompetition
@[expose] public section

/-! Every reached physical invocation has a fixed-list preceding check,
at its *selected* clock. The check is compiled using only its ancestry
addresses and those selected clock values, never the full realized
outside transcript. -/

namespace JSP960.BookJointSurvival.RetainedChecks
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.PriorCompetition JSP960.BookSingleSurvival.Eager Timeline FirstRead

variable {Root : Type*} {g : Graph} {os : List Offer} {L : ℕ}

structure Check (Root : Type*) (g : Graph) (os : List Offer) (L : ℕ) where
  caller : Call Root g os L
  threshold : ℝ
  fuel : ℕ

noncomputable def Check.program (q : Check Root g os L)
    (keep : Call Root g os L → Address Root g os L → Bool) :
    Program (Address Root g os L) ℝ Bool :=
  scanner (catalog ∘ nextCall) q.fuel q.threshold ((catalog q.caller).filter (keep q.caller))

def selectedChecks (fuel : ℕ) (c : Call Root g os L) :
    List (OfferType os) → List ℝ → List (Check Root g os L)
  | [], _ => []
  | _, [] => []
  | T::path, s::times =>
    ⟨c,s,fuel⟩ :: selectedChecks (fuel-1) (nextCall (c,T)) path times

theorem selectedChecks_length (fuel : ℕ) (c : Call Root g os L)
    (path : List (OfferType os)) (times : List ℝ) (h : times.length = path.length) :
    (selectedChecks fuel c path times).length = path.length := by
  induction path generalizing fuel c times with
  | nil => simp [selectedChecks]
  | cons T path ih =>
    cases times with
    | nil => simp at h
    | cons s times =>
      have h' : times.length = path.length := by simpa using h
      simp [selectedChecks,ih _ _ _ h']

/-- A known retained local cutoff is filled by the actual earlier
failed-child list, not by conditioning a child's viability on a
disclosed transcript. -/
theorem preceding_check_of_path
    (get : Address Root g os L → ℝ) (keep : Call Root g os L → Address Root g os L → Bool)
    (fuel : ℕ) (c : Call Root g os L) (parentTime : ℝ)
    (path : List (OfferType os)) (times : List ℝ)
    (hData : (ancestryAddresses c path).map get = times)
    (hPath : pathConditions get fuel c parentTime path) :
    ∀ q ∈ selectedChecks fuel c path times, ((q.program keep).run get).2 = true := by
  induction path generalizing fuel c parentTime times with
  | nil => simp [selectedChecks]
  | cons T path ih =>
    subst times
    cases fuel with
    | zero => simp [pathConditions] at hPath
    | succ k =>
      simp only [ancestryAddresses,List.map_cons,selectedChecks,List.mem_cons,
        Nat.add_sub_cancel] 
      intro q hQ
      rcases hQ with rfl | hQ
      · change ((scanner (catalog ∘ nextCall) (k+1) (get (c,T))
            ((catalog c).filter (keep c))).run get).2 = true
        apply (scanner_succ_survives_iff _ _ _ _ _).mpr
        intro o ho ht
        have hF := hPath.1.2.2 o (List.mem_of_mem_filter ho) ht
        have h := canonicalVisits_replays (nextCall o) k (get o) get
        exact (congrArg Prod.snd h).symm.trans hF
      · exact ih k (nextCall (c,T)) (get (c,T)) _ rfl hPath.2 q hQ

/-- Take an actually reached entry in the full canonical physical book.
It supplies all genuine ancestry and all preceding positive checks on
that ancestry, with fixed times only at the reached core slots. -/
theorem actual_reached_path_recovers_checks
    (get : Address Root g os L → ℝ) (fuel : ℕ) (t : ℝ)
    (cs : List (Call Root g os L)) {a : Call Root g os L} {o : Address Root g os L}
    (h : Timeline.Action.invoke a o ∈ (timedBook get catalog nextCall fuel t cs).1) :
    ∃ c ∈ cs, ∃ path : List (OfferType os), path ≠ [] ∧ path.length ≤ fuel ∧
      (ancestryAddresses c path).getLast? = some o ∧
      (∀ q ∈ selectedChecks fuel c path ((ancestryAddresses c path).map get), ∀ keep,
        ((q.program keep).run get).2 = true) := by
  obtain ⟨c,hc,hT⟩ := timedBook_action_source get catalog nextCall fuel t cs h
  have he := congrArg Prod.fst (timed_forget get catalog nextCall fuel c t)
  change (timed get catalog nextCall fuel c t).1.map forgetCaller =
    (canonicalVisits c fuel t get).1 at he
  have hv : Event.enter o ∈ (canonicalVisits c fuel t get).1 := by
    rw [← he]
    exact List.mem_map_of_mem hT
  obtain ⟨path,hNE,hL,hLast,_,hPath⟩ := actual_path_with_competitor_losses c fuel t get o hv
  exact ⟨c,hc,path,hNE,hL,hLast,fun q hq keep =>
    preceding_check_of_path get keep fuel c t path _ rfl hPath q hq⟩

theorem Check.program_measurable {X : Type*} [MeasurableSpace X] [Fintype Root]
    (q : Check Root g os L) (keep : Call Root g os L → Address Root g os L → Bool)
    (get : X → Address Root g os L → ℝ) (h : ∀ o, Measurable fun x => get x o) :
    MeasurableFibers (fun x => (q.program keep).run (get x)) :=
  scanner_measurable get h _ _ _ measurable_const _

end JSP960.BookJointSurvival.RetainedChecks

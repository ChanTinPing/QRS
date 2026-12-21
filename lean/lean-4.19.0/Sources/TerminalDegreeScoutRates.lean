module

public import TerminalDegreePrivateAbortMass
@[expose] public section

/-! The calibrated true bit and the actual abort cost yield both
certificate rates. The only additional cost of a finite private tape
is the explicit coordinate tie probability. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory Set CriticalQuery CriticalQuery.Predictable
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookSingleSurvival
open Catalog Visits PreparedCalibration
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {I : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq (Address Unit g os L) := Classical.decEq _

theorem degree_scout_checked_sound
    [DecidableEq ((OfferType os)⊕(I×Address Unit g os L))]
    {V : Type*} [LinearOrder V] (i : I) (c : Call Unit g os L) (fuel J : ℕ) (t : V)
    (S : Finset ((OfferType os)⊕(I×Address Unit g os L)))
    (z : Address Unit g os L→V) (b : Bool)
    (h : degreeScoutChecked i c fuel J t S z=some b) :
    (canonicalVisits c fuel t z).2=b := by
  unfold degreeScoutChecked at h
  rw [degree_censored_eval_full_trace] at h
  split at h
  · simp only [Function.comp_id,degreePriorityScout,degree_instrumented_scanner_run,degreeFillEntryValue,
      Option.some.injEq] at h
    exact h
  · cases h

theorem degree_scout_continuous_certificate
    [DecidableEq ((OfferType os)⊕(I×Address Unit g os L))]
    (i : I) (c : Call Unit g os L) (fuel J : ℕ)
    (S : Finset ((OfferType os)⊕(I×Address Unit g os L))) :
    let μ := Measure.pi (fun _ : Address Unit g os L=>clockMeasure)
    let abort := (μ {z | degreeScoutChecked i c fuel J (1:ℝ) S z=none}).toReal
    (callMass c fuel 1).toReal-abort ≤
      (μ {z | degreeScoutChecked i c fuel J (1:ℝ) S z=some true}).toReal ∧
    (μ {z | degreeScoutChecked i c fuel J (1:ℝ) S z≠some false}).toReal ≤
      (callMass c fuel 1).toReal+abort := by
  dsimp only
  let μ := Measure.pi (fun _ : Address Unit g os L=>clockMeasure)
  let chk := degreeScoutChecked i c fuel J (1:ℝ) S
  let truth : Set (Address Unit g os L→ℝ) :=
    {z | (canonicalVisits c fuel 1 z).2=true}
  let Low : Set (Address Unit g os L→ℝ) := {z | chk z=some true}
  let Up : Set (Address Unit g os L→ℝ) := {z | chk z≠some false}
  let Bad : Set (Address Unit g os L→ℝ) := {z | chk z=none}
  have hEq : μ truth=callMass c fuel 1 := by
    unfold callMass
    congr 1
    ext z
    change (canonicalVisits c fuel 1 z).2=true ↔ ((Replay.callScan c fuel (1:ℝ)).run z).2=true
    rw [←congrArg Prod.snd (canonicalVisits_replays c fuel 1 z)]
  have hlo : truth⊆Low∪Bad := by
    intro z hz
    change (canonicalVisits c fuel 1 z).2=true at hz
    cases h : chk z with
    | none => exact Or.inr h
    | some b =>
      have hB := degree_scout_checked_sound i c fuel J 1 S z b h
      exact Or.inl (h.trans (congrArg some (hB.symm.trans hz)))
  have hup : Up⊆truth∪Bad := by
    intro z hz
    change chk z≠some false at hz
    cases h : chk z with
    | none => exact Or.inr h
    | some b =>
      cases b with
      | false => exact (hz h).elim
      | true => exact Or.inl (degree_scout_checked_sound i c fuel J 1 S z true h)
  have hL := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ:=μ) hlo)).trans
    (degree_measure_union_real μ Low Bad)
  have hU := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ:=μ) hup)).trans
    (degree_measure_union_real μ truth Bad)
  rw [hEq] at hL hU
  exact ⟨sub_le_iff_le_add.mpr hL,hU⟩

theorem degree_scout_grid_certificate
    [DecidableEq ((OfferType os)⊕(I×Address Unit g os L))]
    (i : I) (c : Call Unit g os L) (fuel J m : ℕ)
    (S : Finset ((OfferType os)⊕(I×Address Unit g os L))) :
    let μ := Measure.pi (fun _ : Address Unit g os L=>clockMeasure)
    let h := (μ {z | degreeScoutChecked i c fuel J (1:ℝ) S z=none}).toReal
    let e := (Fintype.card (Address Unit g os L):ℝ)^2/(m+1:ℝ)
    let chk := fun z : Address Unit g os L→Fin (m+1)=>
      degreeScoutChecked i c fuel J (Fin.last (m+1)) S (fun a=>Fin.castSucc (z a))
    ((callMass c fuel 1).toReal-h-e≤probability (gridLaw m) (fun z=>chk z=some true)) ∧
    (probability (gridLaw m) (fun z=>chk z≠some false)≤(callMass c fuel 1).toReal+h+e) := by
  dsimp only
  have hM := degree_scout_continuous_certificate i c fuel J S
  have l := (abs_le.mp (degree_private_scout_grid_probability i c fuel J m S (·=some true))).1
  have u := (abs_le.mp (degree_private_scout_grid_probability i c fuel J m S (·≠some false))).2
  dsimp only at hM
  exact ⟨by linarith [hM.1],by linarith [hM.2]⟩

#print axioms degree_scout_grid_certificate
end
end JSP960.TerminalDegreeAdaptive

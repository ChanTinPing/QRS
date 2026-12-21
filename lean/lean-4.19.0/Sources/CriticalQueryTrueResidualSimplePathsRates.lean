module

public import CriticalQueryTrueResidualSimplePathsJointAbort
public import CriticalQueryTrueResidualSimplePathsPrivateProduct
public import TerminalDegreeScoutRates
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset MeasureTheory Set CriticalQuery CriticalQuery.Predictable
open TerminalInvariants RemovalProcess BookJointSurvival
open BookSingleSurvival Catalog Visits Eager Replay
open BookPrivateCavity PreparedCalibration
open scoped Classical ENNReal
noncomputable section
variable {I : Type} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

def p3CanonicalTruth {V : Type*} [LinearOrder V] (cs : List (Call (Fin 3) g os L)) (fuel : ℕ)
    (t : V) (z : Address (Fin 3) g os L→V) : Bool :=
  cs.all (fun c=>(canonicalVisits c fuel t z).2)

theorem p3_priority_plan_value {V : Type*} [LinearOrder V]
    (cs : List (Call (Fin 3) g os L)) (fuel : ℕ) (t : V)
    (z : Event (Address (Fin 3) g os L)→V) :
    ((p3PriorityPlan fuel t cs).run z).2 =
      cs.all (fun c=>(canonicalVisits c fuel t (fun o=>z (.read o))).2) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [p3PriorityPlan,run_bind,Program.run,List.all_cons,
      degree_instrumented_scanner_run,ih]
    rfl

theorem p3_plan_checked_sound {V : Type*} [LinearOrder V]
    [DecidableEq ((OfferType os)⊕(I×Address (Fin 3) g os L))]
    (i : I) (cs : List (Call (Fin 3) g os L)) (fuel J : ℕ) (t : V)
    (S : Finset ((OfferType os)⊕(I×Address (Fin 3) g os L)))
    (z : Address (Fin 3) g os L→V) (b : Bool)
    (h : p3PlanChecked i cs fuel J t S z=some b) :
    p3CanonicalTruth cs fuel t z=b := by
  unfold p3PlanChecked at h
  rw [degree_censored_eval_full_trace] at h
  split at h
  · simpa [p3_priority_plan_value,p3CanonicalTruth,
      degreeFillEntryValue] using h
  · cases h

theorem p3_canonical_truth_book (focus : Fin 3→Finset (HostEdge g))
    (fuel : ℕ) (t : ℝ) (z : Address (Fin 3) g os L→ℝ) :
    p3CanonicalTruth (p3PlanCalls focus) fuel t z=true ↔
      ((book (fun o=>catalog (nextCall o)) fuel
        (rootInput (List.ofFn (id : Fin 3→Fin 3)) focus t)).run z).2=true := by
  rw [book_survives_iff]
  simp only [p3CanonicalTruth, List.all_eq_true,p3PlanCalls,rootInput,List.mem_map,List.mem_ofFn]
  constructor
  · intro h r hr
    obtain ⟨j,⟨i,rfl⟩,rfl⟩:=hr
    have h₀ := h (rootCall (id i) (focus (id i))) ⟨i,rfl⟩
    exact (congrArg Prod.snd (canonicalVisits_replays (rootCall (id i) (focus (id i))) fuel t z)).symm.trans h₀
  · intro h c hc
    obtain ⟨i,rfl⟩:=hc
    rw [congrArg Prod.snd (canonicalVisits_replays (rootCall i (focus i)) fuel t z)]
    exact h (t,catalog (rootCall i (focus i))) ⟨i,⟨i,rfl⟩,rfl⟩

theorem p3_continuous_certificate
    [DecidableEq ((OfferType os)⊕(I×Address (Fin 3) g os L))]
    (i : I) (focus : Fin 3→Finset (HostEdge g)) (fuel J : ℕ)
    (S : Finset ((OfferType os)⊕(I×Address (Fin 3) g os L))) (q ε : ℝ)
    (hq : 0≤q) (hε : 0≤ε) (hε4 : ε≤1/4) :
    let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
    let pass := fun j=>(μ (rootPass (rootCall j (focus j)) fuel (1:ℝ))).toReal
    (∀ j,(1-ε)*q≤pass j ∧ pass j≤(1+ε)*q) →
    let chk := p3PlanChecked i (p3PlanCalls focus) fuel J (1:ℝ) S
    let abort := (μ {z | chk z=none}).toReal
    (1-4*ε)*q^3-abort ≤ (μ {z | chk z=some true}).toReal ∧
    (μ {z | chk z≠some false}).toReal ≤ (1+4*ε)*q^3+abort := by
  dsimp only
  intro h
  let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
  let chk := p3PlanChecked i (p3PlanCalls focus) fuel J (1:ℝ) S
  let truth : Set (Address (Fin 3) g os L→ℝ) :=
    {z | p3CanonicalTruth (p3PlanCalls focus) fuel 1 z=true}
  let Low : Set (Address (Fin 3) g os L→ℝ) := {z | chk z=some true}
  let Up : Set (Address (Fin 3) g os L→ℝ) := {z | chk z≠some false}
  let Bad : Set (Address (Fin 3) g os L→ℝ) := {z | chk z=none}
  have hEq : truth={z | ((book (fun o=>catalog (nextCall o)) fuel
      (rootInput (List.ofFn (id : Fin 3→Fin 3)) focus (1:ℝ))).run z).2=true} := by
    ext z
    exact p3_canonical_truth_book focus fuel 1 z
  have hcal : (1-4*ε)*q^3≤(μ truth).toReal ∧ (μ truth).toReal≤(1+4*ε)*q^3 := by
    rw [hEq]
    exact path_three_private_product_calibrated clockMeasure focus fuel 1 q ε hq hε hε4 h
  have hlo : truth⊆Low∪Bad := by
    intro z hz
    change p3CanonicalTruth (p3PlanCalls focus) fuel 1 z=true at hz
    cases he : chk z with
    | none => exact Or.inr he
    | some b =>
      have hb := p3_plan_checked_sound i (p3PlanCalls focus) fuel J 1 S z b he
      exact Or.inl (he.trans (congrArg some (hb.symm.trans hz)))
  have hup : Up⊆truth∪Bad := by
    intro z hz
    change chk z≠some false at hz
    cases he : chk z with
    | none => exact Or.inr he
    | some b =>
      cases b with
      | false => exact (hz he).elim
      | true => exact Or.inl (p3_plan_checked_sound i (p3PlanCalls focus) fuel J 1 S z true he)
  have hL := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ:=μ) hlo)).trans
    (degree_measure_union_real μ Low Bad)
  have hU := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ:=μ) hup)).trans
    (degree_measure_union_real μ truth Bad)
  exact ⟨sub_le_iff_le_add.mpr (hcal.1.trans hL),hU.trans (add_le_add_right hcal.2 _)⟩

theorem p3_grid_certificate
    [DecidableEq ((OfferType os)⊕(I×Address (Fin 3) g os L))]
    (i : I) (focus : Fin 3→Finset (HostEdge g)) (fuel J m : ℕ)
    (S : Finset ((OfferType os)⊕(I×Address (Fin 3) g os L))) (q ε : ℝ)
    (hq : 0≤q) (hε : 0≤ε) (hε4 : ε≤1/4) :
    let μ := Measure.pi (fun _ : Address (Fin 3) g os L=>clockMeasure)
    let pass := fun j=>(μ (rootPass (rootCall j (focus j)) fuel (1:ℝ))).toReal
    (∀ j,(1-ε)*q≤pass j ∧ pass j≤(1+ε)*q) →
    let h := (μ {z | p3PlanChecked i (p3PlanCalls focus) fuel J (1:ℝ) S z=none}).toReal
    let e := (Fintype.card (Address (Fin 3) g os L):ℝ)^2/(m+1:ℝ)
    let chk := fun z : Address (Fin 3) g os L→Fin (m+1)=>
      p3PlanChecked i (p3PlanCalls focus) fuel J (Fin.last (m+1)) S (fun a=>Fin.castSucc (z a))
    (1-4*ε)*q^3-h-e≤probability (gridLaw m) (fun z=>chk z=some true) ∧
    probability (gridLaw m) (fun z=>chk z≠some false)≤(1+4*ε)*q^3+h+e := by
  dsimp only
  intro h
  have hM := p3_continuous_certificate i focus fuel J S q ε hq hε hε4 h
  have l := (abs_le.mp (p3_private_plan_grid_probability i (p3PlanCalls focus)
    fuel J m S (·=some true))).1
  have u := (abs_le.mp (p3_private_plan_grid_probability i (p3PlanCalls focus)
    fuel J m S (·≠some false))).2
  dsimp only at hM
  exact ⟨by linarith [hM.1],by linarith [hM.2]⟩

#print axioms p3_grid_certificate
end
end JSP960.TerminalDegreeAdaptive.ManySpines


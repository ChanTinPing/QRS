module

public import TerminalDegreePrivatePriorityOrder
public import BookSingleSurvivalPreparedCalibration
public import CriticalQueryIndependentFields
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section

/-! The finite grid probe is never conditioned on no ties. Strict
ordering is used only to compare probabilities, paying the explicit
private finite-coordinate tie error. Lift the deadline *above* the grid. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset MeasureTheory Set CriticalQuery CriticalQuery.Predictable
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookSingleSurvival Catalog Visits
open JSP960.BookPrivateCavity PreparedCalibration JSP960.PriorityClockLaw
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {I : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq (Address Unit g os L) := Classical.decEq _

def degreeFillEntryValue {O V : Type*} (t : V) (x : O→V) : Event O→V
  | .read o=>x o
  | .enter _=>t

def degreeScoutChecked {V : Type*} [LinearOrder V]
    [DecidableEq ((OfferType os)⊕(I×Address Unit g os L))]
    (i : I) (c : Call Unit g os L) (fuel J : ℕ) (t : V)
    (S : Finset ((OfferType os)⊕(I×Address Unit g os L)))
    (x : Address Unit g os L→V) : Option Bool :=
  degreeCensoredEval (degreePhysicalToken i) id (degreePhysicalCapReject J)
    (degreeFillEntryValue t x) S [] (degreePriorityScout c fuel t)

theorem degree_scout_checked_values_only_reads {V : Type*} [LinearOrder V]
    [DecidableEq ((OfferType os)⊕(I×Address Unit g os L))]
    (i : I) (c : Call Unit g os L) (fuel J : ℕ) (t : V)
    (S : Finset ((OfferType os)⊕(I×Address Unit g os L)))
    (x : Event (Address Unit g os L)→V) :
    degreeCensoredEval (degreePhysicalToken i) id (degreePhysicalCapReject J)
      x S [] (degreePriorityScout c fuel t)=
      degreeScoutChecked i c fuel J t S (fun o=>x (Event.read o)) :=
  degree_actual_private_scout_comparison i c fuel J x (degreeFillEntryValue t (fun o=>x (Event.read o))) t t (fun _ _=>Iff.rfl) (fun _=>Iff.rfl) S

theorem degree_unit_private_clocks_ae (A : Type*) [Fintype A] :
    ∀ᵐ x ∂Measure.pi (fun _ : A=>BookPrivateCavity.clockMeasure),
      ∀ a,x a∈Icc (0:ℝ) 1 ∧ x a<1 := by
  rw [Filter.eventually_all]
  intro a
  let M : A→Measure ℝ := fun _=>BookPrivateCavity.clockMeasure
  have he : Filter.Tendsto (fun z : A→ℝ=>z a) (ae (Measure.pi M)) (ae (M a)) :=
    Measure.tendsto_eval_ae_ae (μ:=M) (i:=a)
  have hM : ∀ᵐ y ∂M a,y∈Icc (0:ℝ) 1∧y<1 := by
    have h1 : ∀ᵐ y ∂BookPrivateCavity.clockMeasure,y∈Ioc (0:ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [h1,ae_clock_ne 1] with y hy hn
    exact ⟨⟨hy.1.le,hy.2⟩,lt_of_le_of_ne hy.2 hn⟩
  exact he.eventually hM

theorem degree_chamber_compares_ranks {A V : Type*} [Fintype A] [LinearOrder V]
    (r : GridRank A) (x : A→V) (h : StrictMono (x∘r)) (a b : A) :
    x a<x b ↔ r.symm a<r.symm b := by
  have hh := h.lt_iff_lt (a:=r.symm a) (b:=r.symm b)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hh

set_option maxHeartbeats 950000 in
theorem degree_private_scout_grid_probability
    [DecidableEq ((OfferType os)⊕(I×Address Unit g os L))]
    (i : I) (c : Call Unit g os L) (fuel J m : ℕ)
    (S : Finset ((OfferType os)⊕(I×Address Unit g os L)))
    (test : Option Bool→Prop) :
    |probability (gridLaw m) (fun z : Address Unit g os L→Fin (m+1)=>
      test (degreeScoutChecked i c fuel J (Fin.last (m+1)) S (fun o=>Fin.castSucc (z o))))-
      ((Measure.pi (fun _ : Address Unit g os L=>BookPrivateCavity.clockMeasure))
        {z | test (degreeScoutChecked i c fuel J (1:ℝ) S z)}).toReal| ≤
      (Fintype.card (Address Unit g os L):ℝ)^2/(m+1:ℝ) := by
  classical
  let : NullSingletonClass BookPrivateCavity.clockMeasure := by
    unfold BookPrivateCavity.clockMeasure
    infer_instance
  let A := Address Unit g os L
  let C (z : A→ℝ) := test (degreeScoutChecked i c fuel J (1:ℝ) S z)
  let P (r : GridRank A) := test (degreeScoutChecked i c fuel J (Fin.last (Fintype.card A)) S
    (fun o=>Fin.castSucc (r.symm o)))
  let G (z : A→Fin (m+1)) := test (degreeScoutChecked i c fuel J (Fin.last (m+1)) S
    (fun o=>Fin.castSucc (z o)))
  let h (z : A→ℝ) := ∀ a,z a<1
  have hGood : ∀ᵐ z ∂PriorityClockLaw.clockMeasure (I:=A) BookPrivateCavity.clockMeasure,h z :=
    (degree_unit_private_clocks_ae A).mono (fun z hz a=>(hz a).2)
  refine degree_clock_grid_to_continuous_event BookPrivateCavity.clockMeasure m G C P h hGood ?_ ?_
  · intro z r hz hCut
    have hEq := degree_actual_private_scout_comparison i c fuel J (degreeFillEntryValue (1:ℝ) z)
      (degreeFillEntryValue (Fin.last (Fintype.card A)) (fun o=>Fin.castSucc (r.symm o))) 1
      (Fin.last (Fintype.card A)) (fun a b=>by
        simpa [degreeFillEntryValue] using degree_chamber_compares_ranks r z hz a b)
      (fun a=>by simp [degreeFillEntryValue,hCut a]) S
    exact (congrArg test hEq).to_iff
  · intro z r hz
    have hEq := degree_actual_private_scout_comparison i c fuel J
      (degreeFillEntryValue (Fin.last (m+1)) (fun o=>Fin.castSucc (z o)))
      (degreeFillEntryValue (Fin.last (Fintype.card A)) (fun o=>Fin.castSucc (r.symm o)))
      (Fin.last (m+1)) (Fin.last (Fintype.card A))
      (fun a b=>by simpa [degreeFillEntryValue] using degree_chamber_compares_ranks r z hz a b)
      (fun _=>by simp [degreeFillEntryValue]) S
    exact (congrArg test hEq).to_iff

#print axioms degree_private_scout_grid_probability
end
end JSP960.TerminalDegreeAdaptive

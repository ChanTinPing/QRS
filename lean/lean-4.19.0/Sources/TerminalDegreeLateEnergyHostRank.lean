module

public import BookPrivateCavitySameMStaticPositiveT4HostRank
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival JSP960.BookSingleSurvival
open Catalog Eager Replay PriorCompetition PreparedCalibration PathLayout OffPathEnvelope WitnessMass
open PairScore JSP960.CodegreeMomentAssembly
open scoped ENNReal BigOperators
universe u
noncomputable section
variable {Root : Type u} [Fintype Root] [DecidableEq Root]
variable {g : Graph} {os : List Offer} {L m : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem degree_late_root_product_real (tags : List Root)
    (focus : Root→Finset (HostEdge g)) (fuel : ℕ) (t : ℝ) :
    let E := {get : Address Root g os L→ℝ |
      ((book (fun o=>catalog (nextCall o)) fuel (rootInput tags focus t)).run get).2=true}
    ((Measure.pi (fun _ : Address Root g os L=>clockMeasure)) E).toReal =
       ∏ r∈tags.toFinset,(callMass (rootCall (L:=L) (os:=os) r (focus r)) fuel t).toReal := by
  classical
  have h := canonical_private_book_product (g:=g) (os:=os) (L:=L) clockMeasure
    tags focus fuel t
  dsimp only at h ⊢
  rw [h,ENNReal.toReal_prod]
  rfl

theorem degree_late_host_rank_coupling (tags : List Root) (e : Fin m ≃ OfferType os)
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup)
    (focus : Root→Finset (HostEdge g)) (fuel : ℕ) (hf : m≤fuel) :
    let W := book (fun (o : Address Root g os L)=>catalog (nextCall o)) fuel (rootInput tags focus (1:ℝ))
    |prob (RemovalTerminalLaw.rankOutcomeLaw e)
      (fun r=>t4RootTerminalTest tags focus (RemovalTerminalLaw.terminalGraph g Subtype.val r)) -
      ∏ r∈tags.toFinset,(callMass (rootCall (L:=L) (os:=os) r (focus r)) fuel 1).toReal| ≤
    ((Measure.pi (fun _ : Address Root g os L=>clockMeasure))
      {get | ¬NoConflict (fun o=>o.2) (W.run get).1}).toReal := by
  classical
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have h := t4_book_sharedAbs clockMeasure (fun o : Address Root g os L=>o.2)
    (fun o=>Catalog.catalog (nextCall o)) fuel (rootInput tags focus (1:ℝ))
  dsimp only at h ⊢
  rw [RemovalTerminalLaw.outcome_prob_eq_clock e clockMeasure]
  change |(PriorityClockLaw.clockMeasure clockMeasure
    (RemovalTerminalLaw.graphRankEvent e g Subtype.val (t4RootTerminalTest tags focus))).toReal - _| ≤ _
  rw [←t4_actual_positive_mass_eq_rank_graph hinit hg e fuel hf tags focus]
  have hp := degree_late_root_product_real (g:=g) (os:=os) (L:=L) tags focus fuel 1
  dsimp only at hp
  rw [←hp]
  exact h


#print axioms degree_late_host_rank_coupling
end
end JSP960.BookPrivateCavity.SameM

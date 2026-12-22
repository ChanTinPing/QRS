module


public import BookPrivateCavitySameMStaticPositiveT4Rank
public import BookPrivateCavitySameMStaticPositiveT4Clock
public import BookPrivateCavityRoots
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

theorem t4_root_product_real
    (focus : Root→Finset (HostEdge g)) (fuel : ℕ) (t : ℝ) :
    let tags : List Root := Finset.univ.toList
    let E := {get : Address Root g os L→ℝ |
      ((book (fun o=>catalog (nextCall o)) fuel (rootInput tags focus t)).run get).2=true}
    ((Measure.pi (fun _ : Address Root g os L=>clockMeasure)) E).toReal =
       ∏ r : Root,(callMass (rootCall (L:=L) (os:=os) r (focus r)) fuel t).toReal := by
  classical
  have h := canonical_private_book_product (g:=g) (os:=os) (L:=L) clockMeasure
    (Finset.univ.toList : List Root) focus fuel t
  dsimp only at h ⊢
  rw [h,ENNReal.toReal_prod]
  have ht : ((Finset.univ : Finset Root).toList).toFinset = Finset.univ := by
    ext r
    simp
  rw [ht]
  rfl

theorem t4_fixed_host_rank_coupling (e : Fin m ≃ OfferType os)
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup)
    (focus : Root→Finset (HostEdge g)) (fuel : ℕ) (hf : m≤fuel) :
    let tags : List Root := Finset.univ.toList
    let W := book (fun (o : Address Root g os L)=>catalog (nextCall o)) fuel (rootInput tags focus (1:ℝ))
    |prob (RemovalTerminalLaw.rankOutcomeLaw e)
      (fun r=>t4RootTerminalTest tags focus (RemovalTerminalLaw.terminalGraph g Subtype.val r)) -
      ∏ r : Root,(callMass (rootCall (L:=L) (os:=os) r (focus r)) fuel 1).toReal| ≤
    ((Measure.pi (fun _ : Address Root g os L=>clockMeasure))
      {get | ¬NoConflict (fun o=>o.2) (W.run get).1}).toReal := by
  classical
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let tags : List Root := Finset.univ.toList
  have h := t4_book_sharedAbs clockMeasure (fun o : Address Root g os L=>o.2)
    (fun o=>Catalog.catalog (nextCall o)) fuel (rootInput tags focus (1:ℝ))
  dsimp only at h ⊢
  rw [RemovalTerminalLaw.outcome_prob_eq_clock e clockMeasure]
  change |(PriorityClockLaw.clockMeasure clockMeasure
    (RemovalTerminalLaw.graphRankEvent e g Subtype.val (t4RootTerminalTest tags focus))).toReal - _| ≤ _
  rw [←t4_actual_positive_mass_eq_rank_graph hinit hg e fuel hf tags focus]
  have hp := t4_root_product_real (g:=g) (os:=os) (L:=L) focus fuel 1
  dsimp only at hp
  rw [←hp]
  exact h

omit [DecidableEq Root] in
theorem t4_root_product_sandwich
    (A : Root→ℝ) {q ε : ℝ} (hq : 0≤q) (_hε : 0≤ε) (hε₁ : ε≤1)
    (hA : ∀ r, (1-ε)*q ≤ A r ∧ A r≤(1+ε)*q) :
    (1-ε)^(Fintype.card Root)*q^(Fintype.card Root) ≤ ∏ r,A r ∧
      (∏ r,A r) ≤ (1+ε)^(Fintype.card Root)*q^(Fintype.card Root) := by
  classical
  have h0 (r : Root) : 0≤A r := (mul_nonneg (sub_nonneg.mpr hε₁) hq).trans (hA r).1
  have hlo := Finset.prod_le_prod₀ (s:=(Finset.univ : Finset Root))
    (f:=fun _=>(1-ε)*q) (g:=A) (fun _ _=>mul_nonneg (sub_nonneg.mpr hε₁) hq)
    (fun r _=>(hA r).1)
  have hhi := Finset.prod_le_prod₀ (s:=(Finset.univ : Finset Root))
    (f:=A) (g:=fun _=>(1+ε)*q) (fun r _=>h0 r) (fun r _=>(hA r).2)
  simpa only [Finset.prod_const,Finset.card_univ,mul_pow] using And.intro hlo hhi

end
end JSP960.BookPrivateCavity.SameM


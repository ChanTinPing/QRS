module

public import BookSingleSurvivalPairScore
public import BookPrivateCavityBookLaw
@[expose] public section

/-! # The actual rectangle probability is the calibrated private book mass -/
namespace JSP960.BookSingleSurvival.PrivacyMass
open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival JSP960.BookPrivateCavity
open Catalog Replay Eager Observable BlockAssembly ConcreteBlocks FirstKeep ContinuousConditioning
open scoped BigOperators ENNReal
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem block_mass_eq_private_book
    {Root : Type*} [Fintype Root] [DecidableEq Root]
    {g : Graph} {os : List Offer} {L : ℕ}
    (tags : List Root) (focus : Root → Finset (HostEdge g)) (fuel : ℕ) (hf : fuel ≤ L) (t : ℝ) :
    (Measure.pi (fun i : Owner Root os => law (g:=g) (L:=L) i))
      (allKeep (blockKeep tags focus fuel t)) =
    (Measure.pi (fun _ : Address Root g os L => clockMeasure))
      {get | ((book (fun o => catalog (nextCall o)) (fuel+1)
        (rootInput tags focus t)).run get).2 = true} := by
  classical
  let A : Set (Address Root g os L → ℝ) :=
    {get | ((book (fun o => catalog (nextCall o)) (fuel+1)
      (rootInput tags focus t)).run get).2 = true}
  have hA : MeasurableSet A :=
    book_run_event_measurable _ _ _ id (fun o => measurable_pi_apply o) (fun z => z.2 = true)
  have he : allKeep (blockKeep (L:=L) (os:=os) tags focus fuel t) =
      flatten firstBlock ⁻¹' A := by
    ext x
    exact (book_positive_iff_blockKeep tags focus t fuel hf x).symm
  rw [he]
  exact (flatten_preserves clockMeasure (firstBlock (Root:=Root) (g:=g) (os:=os) (L:=L))).measure_preimage hA.nullMeasurableSet

end
end JSP960.BookSingleSurvival.PrivacyMass


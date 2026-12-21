module

public import TrueFourCycleDecodedMarkedSeries
@[expose] public section

/-! Adapt an actual priced packet to the completely fixed decoding
interface of the stopped-prefix marked sum. The certificate event on
the right is evaluated from the decoded stamp, not an earlier clock
witness or a newly conditioned graph. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory
noncomputable section

theorem actual_priced_packet_is_annealed_witness
    {g : Graph} {os : List Offer} {n b j c J W B D Max : ℕ}
    (seed : Finset Edge) (seen : Finset ℕ) (fallback : Fin J)
    (replica : Offer → Fin J → Offer → Fin W)
    (stamp : StampedMixedShape n seed.card b j c J)
    (G : LabelledPlane PhysicalShapeNode) (E M : Finset Edge) (target : Offer)
    (hSize : G.shapeBan.card = b) (hb : b < Max)
    (hCode : decodeNumericShape seed seen stamp.1 = some (G,E,M))
    (hPivot : decodePivotInScaffold (G.decodedScaffold seed E) stamp.2.1.1 stamp.2.1.2 = some target)
    (hCard : (G.decodedScaffold seed E).card = seed.card+j+2*b)
    (hSupport : G.decodedScaffold seed E ⊆ g.toFinset)
    (x : OfferType os × Fin W → ℝ)
    (hActual : mixedPairCertificate (g := g) G seed M B D
      (decodeMixedJobWord G hSize fallback stamp.2.2) (replica target) x)
    {α β : ℝ}
    (hCost : (PriorityClockLaw.clockMeasure clockMeasure {y : OfferType os × Fin W → ℝ |
      mixedPairCertificate (g := g) G seed M B D
        (decodeMixedJobWord G hSize fallback stamp.2.2) (replica target) y}).toReal ≤
        β*α^b/(b.factorial : ℝ)) :
    ∃ (d : Fin Max) (code : StampedMixedShape n seed.card d.val j c J) (S : DecodedMixedStamp d.val),
      decodeMixedStamp seed seen code = some S ∧ S.pivot = target ∧
      (S.shape.decodedScaffold seed S.extras).card = seed.card+j+2*d.val ∧
      S.shape.decodedScaffold seed S.extras ⊆ g.toFinset ∧
      x ∈ stampedMixedEvent (g := g) (os := os) seed seen B D fallback replica code ∧
      (PriorityClockLaw.clockMeasure clockMeasure
        (stampedMixedEvent (g := g) (os := os) seed seen B D fallback replica code)).toReal ≤
        β*α^d.val/(d.val.factorial : ℝ) := by
  let S : DecodedMixedStamp b := ⟨G,E,M,target,hSize⟩
  have hDec := decodeMixedStamp_of seed seen stamp S hCode hPivot
  refine ⟨⟨b,hb⟩,stamp,S,hDec,rfl,hCard,hSupport,?_ ,?_⟩
  · unfold stampedMixedEvent
    rw [hDec]
    exact hActual
  · unfold stampedMixedEvent
    rw [hDec]
    exact hCost

end
end JSP960.TrueFourCycle


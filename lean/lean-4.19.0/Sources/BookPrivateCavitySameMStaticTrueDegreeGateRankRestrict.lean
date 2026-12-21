module

public import BookPrivateCavitySameMStaticTrueDegreeGateScanLaw
public import BookJointSurvivalOrderLaw
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open MeasureTheory
open scoped ENNReal Classical
noncomputable section

theorem degree_gate_rank_filter_le (A : List Offer) (hA : A.Nodup)
    (keep : Offer→Bool) (P : List Offer→Bool) :
    prob (rankOutcomeLaw (Fintype.equivFin (OfferType A)).symm) (fun ρ=>P ((rankList ρ).filter keep)) ≤
      prob (rankOutcomeLaw (Fintype.equivFin (OfferType (A.filter keep))).symm) (fun ρ=>P (rankList ρ)) := by
  rw [←orderedEvent_mass_eq_uniform_rank A (fun B=>P (B.filter keep)),
    ←orderedEvent_mass_eq_uniform_rank (A.filter keep) P]
  letI : IsProbabilityMeasure (JSP960.BookJointSurvival.offerClock (A.filter keep)) := by
    unfold JSP960.BookJointSurvival.offerClock JSP960.PriorityClockLaw.clockMeasure
    infer_instance
  exact ENNReal.toReal_mono (measure_ne_top _ _) (orderedEvent_restrict_mass_le A hA keep (fun B=>P B=true))

theorem degree_gate_rank_filter_eq (A : List Offer) (hA : A.Nodup)
    (keep : Offer→Bool) (P : List Offer→Bool) :
    prob (rankOutcomeLaw (Fintype.equivFin (OfferType A)).symm) (fun ρ=>P ((rankList ρ).filter keep)) =
      prob (rankOutcomeLaw (Fintype.equivFin (OfferType (A.filter keep))).symm) (fun ρ=>P (rankList ρ)) := by
  have hLe := degree_gate_rank_filter_le A hA keep P
  have hN := degree_gate_rank_filter_le A hA keep (fun B=> !P B)
  have h1 := actual_gate_probability_complement (rankOutcomeLaw (Fintype.equivFin (OfferType A)).symm)
    (fun ρ=>P ((rankList ρ).filter keep))
  have h2 := actual_gate_probability_complement
    (rankOutcomeLaw (Fintype.equivFin (OfferType (A.filter keep))).symm) (fun ρ=>P (rankList ρ))
  linarith only [hLe,hN,h1,h2]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

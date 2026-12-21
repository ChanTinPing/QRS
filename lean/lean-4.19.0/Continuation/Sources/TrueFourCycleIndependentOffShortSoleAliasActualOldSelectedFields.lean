module

public import TrueFourCycleIndependentOffShortOriginalFullLocalAtlas
public import TrueFourCycleIndependentOffShortSoleAliasActualOldRowBind
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

theorem off_second_return_old_iff (u v w z : Bool) (r m k : ℕ) :
    offSecondSector u v w z r m k = .returnOld ↔
      u=false ∧ v=true ∧ w=true ∧ r=1 ∧ z=true := by
  cases u <;> cases v <;> cases w <;> cases z <;>
    by_cases h0 : r=0 <;> by_cases h1 : r=1 <;> by_cases h2 : r=2 <;>
    by_cases hk : m<k <;> simp_all [offSecondSector]
  all_goals split <;> simp

/-- Decode the actual old bin, including the complete ancestral
footprint. In particular .returnOld alone does not constrain arm
length; restrict the lengths of the original sector separately. -/
theorem off_short_old_original_selector_fields
    (N d l r k cutoff : ℕ) (G : Graph) (base : Offer)
    (z : {z // z∈degreeGateNativeMarkedSector N d l r k G})
    (hOld : offNativeSelectedMarkedSector N d l r k cutoff G base z=.returnOld) :
    let T := liveProposals (physicalCompleteOffers N) G
    let C := degreeGateLayers T (degreeGateCoverStart z.val.1.1 z.val.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.val.1.1 z.val.1.2 base) d
    let J := offNativeSelectedMarkLift N d l r k G base z.val z.property
    let U := offShortFormalPairSupport C hs J.t J.u J.ht J.hu
    offNativeNested C hs J.t J.u J.ht J.hu=false ∧
      ((offExposeEndpoints (degreeGateBirthParent J.t))∩
        (offExposeEndpoints (degreeGateBirthParent J.u))).Nonempty ∧
      (offExposeEndpoints (degreeGateBirthParent J.t)).image C.φ=
        (offExposeEndpoints (degreeGateBirthParent J.u)).image C.φ ∧
      U.card-(U.image C.φ).card=1 ∧ J.third∈U.image C.φ := by
  intro T C hs J U
  unfold offNativeSelectedMarkedSector OffNativeOrderedMarkLift.sector
    offOriginalMarkedSector offNativeExposureSector at hOld
  dsimp only at hOld
  have h := (off_second_return_old_iff _ _ _ _ _ _ _).mp hOld
  exact ⟨h.1,of_decide_eq_true h.2.1,of_decide_eq_true h.2.2.1,
    h.2.2.2.1,of_decide_eq_true h.2.2.2.2⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

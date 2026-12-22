module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleNativeRawSixCapacity
public import TrueFourCycleOpenWedgeDirtyCover
@[expose] public section

/-! The owner roster uses storage 2q, while the common stopped
tracking/cavity estimate is written at storage q. Both use the
same depth q and the same physical marks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

theorem literal_native_raw_six_mark_capacity_invariant
    (b : ℕ) (hb : b≤B) (phys : OfferType os≃Fin m) (p : OfferType os)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) :
    literalNativeRawSixMark phys p q (fun j=>lowerCapacityCall b (r j)) t x =
      literalNativeRawSixMark phys p q r t x := by
  unfold literalNativeRawSixMark
  congr 1
  apply congrArg List.ofFn
  funext i
  let z (o : OfferType os) := x (o,(sixSelectorMode i).pick phys p o)
  have h := raw_timed_project_capacity b hb z q (r (sixSelectorRoot i)) (t (sixSelectorRoot i))
  exact congrArg Prod.snd h

theorem literal_open_wedge_small_capacity_invariant
    (hi : ∀ U∈os,Eligible g U) (b : ℕ) (hb : b≤B) (seed : Finset Edge) (seen : Finset ℕ)
    (phys : OfferType os≃Fin m) (p : OfferType os)
    (q : ℕ) (r : Fin 3→Call Unit g os B) (t : Fin 3→ℝ) :
    openWedgeRawSmall hi seed seen phys p q (fun j=>lowerCapacityCall b (r j)) t =
      openWedgeRawSmall hi seed seen phys p q r t := by
  ext x
  unfold openWedgeRawSmall
  simp only [Set.mem_ofPred_eq,true_raw_six_extra_ignores_capacity hi b hb q phys p r t x seed seen]

end
end JSP960.TrueFourCycle

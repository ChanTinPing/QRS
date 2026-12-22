module

public import BookPrivateCavitySameMStaticTrueDegreeAuxGeometry
public import RemovalTerminalLawEarlyTrackingBFLMomentLaw
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators Classical
noncomputable section

theorem degreeAuxMean_nonneg (T : Finset Offer) (good : ℕ→Graph→Prop)
    (pay : Graph→ℝ) (h : ∀ G,0≤pay G) (k i : ℕ) (z : DegreeAuxState) :
    0≤degreeAuxMean T good pay k i z := by
  induction k generalizing i z with
  | zero => exact h _
  | succ k ih =>
    exact div_nonneg (sum_nonneg (fun _ _=>ih _ _)) (Nat.cast_nonneg _)

theorem degree_aux_dominates_actual_good (T : Finset Offer) (good : ℕ→Graph→Prop)
    (pay : Graph→ℝ) (hPay : ∀ G,0≤pay G) (k i : ℕ) (G : Graph) :
    guardedHostMean T good pay k i G≤degreeAuxMean T good pay k i ⟨G,false⟩ := by
  induction k generalizing i G with
  | zero =>
    unfold guardedHostMean degreeAuxMean
    split
    · exact le_rfl
    · exact hPay _
  | succ k ih =>
    by_cases hG : good i G
    · by_cases hL : (liveProposals T G).Nonempty
      · have hT : degreeAuxTrue T good i ⟨G,false⟩ := ⟨rfl,hG,hL⟩
        unfold guardedHostMean degreeAuxMean degreeAuxRoster
        rw [ite_eq_left hG,ite_eq_left hT]
        dsimp only
        rw [sum_map,card_map]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact sum_le_sum (fun t _=>ih (i+1) (removeOffer G t))
      · have hE : liveProposals T G=∅ := not_nonempty_iff_eq_empty.mp hL
        unfold guardedHostMean
        rw [ite_eq_left hG,hE,sum_empty,zero_div]
        exact degreeAuxMean_nonneg T good pay hPay _ _ _
    · unfold guardedHostMean
      rw [ite_eq_right hG]
      exact degreeAuxMean_nonneg T good pay hPay _ _ _

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

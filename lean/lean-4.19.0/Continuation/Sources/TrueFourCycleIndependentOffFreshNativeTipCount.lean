module

public import TrueFourCycleIndependentOffFreshLongPathTipRelative
public import TrueFourCycleIndependentOffFreshReverseFace
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offFreshIncidentOffers (T : Finset Offer) (a v : ℕ) : Finset Offer :=
  T.filter (fun τ => canonicalEdge a v∈τ.edges)

def offFreshActualTipOffers (T : Finset Offer) (a v : ℕ) (F : Finset ℕ) : Finset Offer :=
  (offFreshIncidentOffers T a v).filter
    (fun τ => degreeGateThird (canonicalEdge a v) τ ∉ F)

/-- In the literal native catalogue, each forbidden physical label
cuts at most one candidate, independently of the size of that
candidate's descendant cone. -/
theorem off_fresh_actual_tip_forbidden_card (T : Finset Offer) (a v : ℕ) (F : Finset ℕ) :
    let R := offFreshIncidentOffers T a v
    let U := offFreshActualTipOffers T a v F
    U.card ≤ R.card ∧ R.card≤U.card+F.card := by
  intro R U
  let q (τ : Offer) := degreeGateThird (canonicalEdge a v) τ
  let W := R.filter (fun τ => q τ∈F)
  have hInj : Set.InjOn q (↑W : Set Offer) := by
    intro τ hτ σ hσ hEq
    apply degree_gate_offer_third_injective (canonicalEdge a v) τ σ
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
    · exact hEq
  have hW : W.card≤F.card := by
    rw [←Finset.card_image_of_injOn hInj]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hτ).2
  have hUnion : U∪W=R := by
    ext τ
    change τ∈R.filter (fun τ=>q τ∉F) ∪ R.filter (fun τ=>q τ∈F) ↔ τ∈R
    simp only [Finset.mem_union,Finset.mem_filter]
    tauto
  have hSep : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro τ hτ hW
    exact (Finset.mem_filter.mp hτ).2 (Finset.mem_filter.mp hW).2
  have hCard : R.card=U.card+W.card := by rw [←hUnion,Finset.card_union_of_disjoint hSep]
  omega

/-- Actual per-path tip count at the same h. Error from forbidden
labels is added to, rather than silently included in, row tracking. -/
theorem off_fresh_actual_tip_relative_of_row
    (T : Finset Offer) (a v : ℕ) (F : Finset ℕ) (h ε δ : ℝ)
    (hTrack : |((offFreshIncidentOffers T a v).card:ℝ)-h|≤ε*h)
    (hBudget : (F.card:ℝ)≤δ*h) :
    |((offFreshActualTipOffers T a v F).card:ℝ)-h|≤(ε+δ)*h := by
  obtain ⟨hU,hR⟩ := off_fresh_actual_tip_forbidden_card T a v F
  have hU' : ((offFreshActualTipOffers T a v F).card:ℝ)≤
      ((offFreshIncidentOffers T a v).card:ℝ) := by exact_mod_cast hU
  have hR' : ((offFreshIncidentOffers T a v).card:ℝ)≤
      ((offFreshActualTipOffers T a v F).card:ℝ)+(F.card:ℝ) := by exact_mod_cast hR
  have ht := abs_le.mp hTrack
  apply abs_le.mpr
  constructor <;> nlinarith only [ht.1,ht.2,hU',hR',hBudget]

#print axioms off_fresh_actual_tip_forbidden_card
#print axioms off_fresh_actual_tip_relative_of_row
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

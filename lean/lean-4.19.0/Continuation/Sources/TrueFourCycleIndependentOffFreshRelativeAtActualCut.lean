module

public import TrueFourCycleIndependentOffFreshActualCutCard
public import TrueFourCycleIndependentOffFreshSignedTwoArmPayment
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Reindex the native coefficient payment onto the prescribed common
clock cut of its geometric chart. This is the common per-cell sign
and weight to feed the short exact-count or long calibrated-count
payment, without choosing a different k per term. -/
theorem off_fresh_signed_relative_at_actual_cut
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (m n : DegreeGateWordOffer) (hm : m∈degreeGateDirectRoster T d e p)
    (hn : n∈degreeGateDirectRoster T d e p)
    (k : ℕ) (hkm : k≤m.1.length) (hkn : k≤n.1.length)
    (hk : ∀ i,DegreeGateSharedIndex m.1 n.1 i↔i<k)
    (C h η : ℝ) :
    let P := degreeGatePositiveSelected (degreeGateDirectRoster T d e p) m n
    let W k₀ := degreeGateModelQ h 1 * degreeGateForkMass h (m.1.length-k₀) (n.1.length-k₀) k₀ 1
    (∃ k₀,k₀≤m.1.length ∧ k₀≤n.1.length ∧ P.card=(m.1.length-k₀)+(n.1.length-k₀)+k₀ ∧
      |C-(-1:ℝ)^(offFreshNativeSignedExponent d m n)*W k₀|≤η*W k₀) →
    |C-(-1:ℝ)^((m.1.length-k)+(n.1.length-k)+k)*W k|≤η*W k := by
  intro P W hNative
  obtain ⟨k₀,hm₀,hn₀,hP₀,hBound⟩ := hNative
  have hP₁ := off_fresh_positive_selected_card_from_cut T d e p m n hm hn k hkm hkn hk
  change P.card=(m.1.length-k)+(n.1.length-k)+k at hP₁
  have hK : k₀=k := by omega
  subst k₀
  have hML := (degree_gate_direct_roster_spec T d e p m.1 m.2).mp hm
  have hNL := (degree_gate_direct_roster_spec T d e p n.1 n.2).mp hn
  have hσ := off_fresh_native_exponent_is_pooled_length d m n k hML.2.1 hNL.2.1 hkm hkn hk
  rw [hσ,pow_add] at hBound
  norm_num at hBound
  exact hBound

#print axioms off_fresh_signed_relative_at_actual_cut
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

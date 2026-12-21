module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostSectorUnion
public import BookPrivateCavitySameMStaticTrueDegreeGateSectorL2
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped Classical BigOperators Topology
noncomputable section

theorem degree_gate_guarded_mean_image_union {α β γ : Type*}
    (A : Finset Offer) (good : ℕ → Graph → Prop) (G : Graph) (n i : ℕ)
    (X : Finset α) (F : α → Graph → Finset β) (f : α → β → γ) :
    guardedHostMean A good (fun H => ((X.biUnion fun x => (F x H).image (f x)).card:ℝ)) n i G ≤
      ∑ x∈X, guardedHostMean A good (fun H => ((F x H).card:ℝ)) n i G := by
  rw [←guardedHostMean_finite_sum]
  apply degree_gate_guarded_mean_mono_terminal
  intro H _
  have h : (X.biUnion fun x => (F x H).image (f x)).card ≤ ∑ x∈X,(F x H).card := by
    exact (card_biUnion_le (s:=X) (t:=fun x => (F x H).image (f x))).trans
      (sum_le_sum fun _ _=>card_image_le)
  exact_mod_cast h

theorem degree_gate_guarded_mean_finset_union {α : Type*}
    (A : Finset Offer) (good : ℕ → Graph → Prop) (G : Graph) (n i : ℕ)
    (X Y : Graph → Finset α) :
    guardedHostMean A good (fun H => ((X H ∪ Y H).card:ℝ)) n i G ≤
      guardedHostMean A good (fun H => ((X H).card:ℝ)) n i G +
      guardedHostMean A good (fun H => ((Y H).card:ℝ)) n i G := by
  rw [← degree_gate_guarded_mean_add]
  apply degree_gate_guarded_mean_mono_terminal
  intro H _
  exact_mod_cast (card_union_le (X H) (Y H))

theorem degree_gate_guarded_mean_finset_biUnion {α β : Type*}
    (A : Finset Offer) (good : ℕ → Graph → Prop) (G : Graph) (n i : ℕ)
    (X : Finset α) (F : α → Graph → Finset β) :
    guardedHostMean A good (fun H => ((X.biUnion fun x => F x H).card:ℝ)) n i G ≤
      ∑ x∈X, guardedHostMean A good (fun H => ((F x H).card:ℝ)) n i G := by
  have h := degree_gate_guarded_mean_image_union A good G n i X F (fun _ => id)
  simpa using h

theorem degree_gate_injective_sector_guarded_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ lowerCommonSteps N, ∀ l r k : ℕ,
      ∀ D : DegreeGateForkPlanCode k (l-k) (r-k),
      let s := k+(l-k)+(r-k)
      (2+2*(s:ℝ))≤K*(Real.log (N:ℝ))^2 →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => ((degreeGateInjectiveSectorImage N (physicalCompleteOffers N) G l r k D).card:ℝ))
        h 0 (physicalCompleteGraph N) ≤
        ((s:ℝ)+2)^2 * ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*((N:ℝ)*p^2)^s) := by
  filter_upwards [degree_gate_host_actual_injective_inventory_mean hc hca hcw hcm K] with N hM
  intro h hh l r k D s hSize p
  let A := physicalCompleteOffers N
  let good := t4ActualGood N a
  let P := degreeGateForkPlan k (l-k) (r-k) D
  let Z := List.range (l+(r-k))
  let E := fun I : DegreeGatePlanLabels N s =>
    degreeGateCountDecodedEnds A l r k (degreeGateForkBit D) D.2 Z I (degreeGateCountPrefix I)
  let X := degreeGateHostChordSlots s P
  let F := fun x H => degreeGateHostInjectiveInventory N s A P x E H
  let decode := fun (_ : Edge) (z : DegreeGatePlanLabels N s × Offer) =>
    degreeGateCountDecode A l r k (degreeGateForkBit D) D.2 Z z.1 (degreeGateCountPrefix z.1) z.2
  let B := (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*((N:ℝ)*p^2)^s
  have hB : 0≤B := by dsimp [B]; positivity
  have H := degree_gate_guarded_mean_image_union A good (physicalCompleteGraph N) h 0 X F decode
  refine H.trans ?_
  calc
    _ ≤ ∑ x∈X, B := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hX,hN,hAbsent⟩ := (degree_gate_host_chord_slots_mem s P x).mp hx
      exact hM h hh s P x hX hN hAbsent hSize E
    _ = (X.card:ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast degree_gate_host_chord_slots_card s P) hB

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

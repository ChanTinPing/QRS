module

public import TrueFourCycleIndependentOffNativeActualNestedFixedTail
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualInventory
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Decode using an arbitrary dummy mark only to recover the two words.
A left mark nested in the right word is determined by the recorded
positive offer at the left word's length. No live-row mark multiplier. -/
def offNativeNestedLeftMark {N s : ℕ} (A : Finset Offer) (l r k : ℕ)
    (D : ℕ→Bool) (b : Bool) (Z : List ℕ) (dummy : Offer)
    (I : DegreeGatePlanLabels N s) (O : List ℕ) : Finset Offer :=
  ((degreeGateCountDecode A l r k D b Z I O dummy).2.1.2[l]?.map Prod.fst).toFinset

theorem off_native_nested_left_mark_card {N s : ℕ} (A : Finset Offer) (l r k : ℕ)
    (D : ℕ→Bool) (b : Bool) (Z : List ℕ) (dummy : Offer)
    (I : DegreeGatePlanLabels N s) (O : List ℕ) :
    (offNativeNestedLeftMark A l r k D b Z dummy I O).card≤1 := by
  unfold offNativeNestedLeftMark
  generalize (degreeGateCountDecode A l r k D b Z I O dummy).2.1.2[l]?.map Prod.fst=F
  cases F <;> simp

theorem off_native_nested_left_mark_mem_of_exact_decode {N s : ℕ} (A : Finset Offer)
    (l r k : ℕ) (hk : k≤l) (D : ℕ→Bool) (b : Bool) (Z : List ℕ)
    (hAll : ∀ i<l+(r-k),i∈Z) (dummy : Offer)
    (I : DegreeGatePlanLabels N s) (O : List ℕ) (W V : DegreeGateWord) (τ : Offer) (f : Edge)
    (hMatch : degreeGateForkMatches A (degreeGateCountRoot I) l r k D b Z O (W,V))
    (hAt : V[l]?=some (τ,f)) :
    τ∈offNativeNestedLeftMark A l r k D b Z dummy I O := by
  unfold offNativeNestedLeftMark
  rw [degree_gate_count_decode_exact A l r k hk D b Z hAll O I dummy W V hMatch]
  simp [hAt]

def offNativeNestedPaidInventory (N s : ℕ) (A : Finset Offer)
    (Q : List DegreeGateCompletionSlot) (P₀ : ℕ→Option (ℕ×Bool)) (x : Edge)
    (P : DegreeGatePlanLabels N s→List ℕ→ℕ×ℕ) (S : DegreeGatePlanLabels N s→List ℕ)
    (mark : DegreeGatePlanLabels N s→List ℕ→Finset Offer) (G : Graph) :=
  degreeGatePaidMarkerCompletions (degreeGatePaidPrefixRoster (N:=N) (s:=s) P₀ x G)
    (liveProposals A G) P
    (fun f : DegreeGatePlanLabels N s=>(univ : Finset (Fin (s+2))).image fun j=>(f j).val) Q S mark

/-- Real stopped pocket before the first repeat, with one pinned
completion and a deterministic final mark. Unlike the generic
repeated sector, exponent fresh does not have a +1. -/
theorem off_native_nested_actual_paid_inventory_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ s : ℕ,∀ P₀ : ℕ→Option (ℕ×Bool),
    ∀ x : Edge,x.1<x.2→x.2<s+2→x∉degreeGateSlotTemplate (degreeGateSymbolicParents P₀ s) →
    (2+2*(s:ℝ))≤K*(Real.log (N:ℝ))^2 →
    ∀ L : ℕ,(1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) i≤L →
    ∀ (Q : List DegreeGateCompletionSlot) (P : DegreeGatePlanLabels N s→List ℕ→ℕ×ℕ)
      (S : DegreeGatePlanLabels N s→List ℕ) (mark : DegreeGatePlanLabels N s→List ℕ→Finset Offer),
    (∀ f W,(mark f W).card≤1) → Q.count .repeated=1 →
    let p := degreeAuxMass N i/degreeAuxMass N 0
    guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
      (fun G=>((offNativeNestedPaidInventory N s (physicalCompleteOffers N) Q P₀ x P S mark G).card:ℝ))
      i 0 (physicalCompleteGraph N) ≤
      ((L:ℝ)^(Q.count .fresh)*(s+2))*
        ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*((N:ℝ)*p^2)^s) := by
  filter_upwards [degree_gate_host_actual_plan_mean hc hca hcw hcm K] with N hPlan
  intro i hi s P₀ x hx hx2 hAbsent hSize L hL Q P S mark hMark hQ p
  let A := physicalCompleteOffers N
  let ok := t4ActualGood N a
  let R (G : Graph) := degreeGatePaidPrefixRoster (N:=N) (s:=s) P₀ x G
  let B : ℝ := (L:ℝ)^(Q.count .fresh)*(s+2)
  have hB : 0≤B := by unfold B; positivity
  refine (degree_gate_guarded_mean_mono_terminal A ok _ (fun G=>B*((R G).card:ℝ)) i 0 (physicalCompleteGraph N)
    (fun G hG=>?_)).trans ?_
  · have hRow := degree_gate_native_host_row_bound N a i L G (by simpa [ok] using hG) hL
    let V (f : DegreeGatePlanLabels N s) := (univ : Finset (Fin (s+2))).image fun j=>(f j).val
    have hV (f : DegreeGatePlanLabels N s) : (V f).card≤s+2 := by
      simpa [V] using (card_image_le (s:=(univ : Finset (Fin (s+2)))) (f:=fun j=>(f j).val))
    have H := degree_gate_paid_marker_completions_card (R G) (liveProposals A G) P V Q S mark
      L (s+2) 1 hRow (fun f _=>hV f) (fun f _ W=>hMark f W)
    rw [hQ,pow_one,mul_one] at H
    change ((offNativeNestedPaidInventory N s A Q P₀ x P S mark G).card:ℝ) ≤ B*(R G).card
    have H' : ((offNativeNestedPaidInventory N s A Q P₀ x P S mark G).card:ℝ)≤(R G).card*B := by
      unfold B
      exact_mod_cast H
    simpa only [mul_comm] using H'
  · rw [guardedHostMean_mul]
    exact mul_le_mul_of_nonneg_left (hPlan i hi s P₀ x hx hx2 hAbsent hSize) hB

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

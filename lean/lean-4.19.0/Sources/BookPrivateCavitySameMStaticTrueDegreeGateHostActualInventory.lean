module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostGoodMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped Classical BigOperators Topology
noncomputable section

abbrev DegreeGatePlanLabels (N s : ℕ) := Fin (s+2)→Fin N

def degreeGateHostActualRepeatedInventory (N s : ℕ) (A : Finset Offer)
    (Q : List DegreeGateCompletionSlot) (P₀ : ℕ→Option (ℕ×Bool)) (x : Edge)
    (P : DegreeGatePlanLabels N s→List ℕ→ℕ×ℕ) (S : DegreeGatePlanLabels N s→List ℕ)
    (ends : DegreeGatePlanLabels N s→List ℕ→Edge×Edge) (G : Graph) :=
  let T := liveProposals A G
  let R := degreeGatePaidPrefixRoster (N:=N) (s:=s) P₀ x G
  let V := fun f : DegreeGatePlanLabels N s => (univ : Finset (Fin (s+2))).image fun j => (f j).val
  degreeGatePaidMarkerCompletions R T P V Q S
    (fun f W =>
      let F := ends f W
      T.filter fun t =>
        canonicalEdge F.1.1 F.1.2∈t.edges ∧ canonicalEdge F.2.1 F.2.2∈t.edges)

theorem degree_gate_host_actual_repeated_inventory_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ lowerCommonSteps N, ∀ s : ℕ,∀ P₀ : ℕ→Option (ℕ×Bool),
      ∀ x : Edge, x.1<x.2 → x.2<s+2 → x∉degreeGateSlotTemplate (degreeGateSymbolicParents P₀ s) →
      (2+2*(s:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) h≤L →
      ∀ (Q : List DegreeGateCompletionSlot) (P : DegreeGatePlanLabels N s→List ℕ→ℕ×ℕ)
        (S : DegreeGatePlanLabels N s→List ℕ) (ends : DegreeGatePlanLabels N s→List ℕ→Edge×Edge),
      Q.count .repeated=1 →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => ((degreeGateHostActualRepeatedInventory N s (physicalCompleteOffers N)
          Q P₀ x P S ends G).card:ℝ)) h 0 (physicalCompleteGraph N)
        ≤ ((L:ℝ)^(Q.count .fresh+1)*(s+2)) *
          ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*((N:ℝ)*p^2)^s) := by
  filter_upwards [degree_gate_host_actual_plan_mean hc hca hcw hcm K] with N hM
  intro h hh s P₀ x hx hX hAbsent hSize L hL Q P S ends hQ p
  let A := physicalCompleteOffers N
  let good := t4ActualGood N a
  let F (G : Graph) := ((degreeGateHostActualRepeatedInventory N s A Q P₀ x P S ends G).card:ℝ)
  let R (G : Graph) := degreeGatePaidPrefixRoster (N:=N) (s:=s) P₀ x G
  let B := ((L:ℝ)^(Q.count .fresh+1)*(s+2))
  have hB : 0≤B := by dsimp [B]; positivity
  have hPoint (G : Graph) (hG : good (0+h) G) : F G≤B*(R G).card := by
    have hR := degree_gate_native_host_row_bound N a h L G (by simpa [good] using hG) hL
    have hV (f : DegreeGatePlanLabels N s) :
        (((univ : Finset (Fin (s+2))).image fun j => (f j).val).card)≤s+2 := by
      simpa using (card_image_le (s:=(univ : Finset (Fin (s+2)))) (f:=fun j => (f j).val))
    have hC := degree_gate_paid_marker_count_one_repeat (R G) (liveProposals A G) P
      (fun f => (univ : Finset (Fin (s+2))).image fun j => (f j).val) Q S
      (fun f W => let FF := ends f W; (liveProposals A G).filter fun t =>
        canonicalEdge FF.1.1 FF.1.2∈t.edges ∧ canonicalEdge FF.2.1 FF.2.2∈t.edges)
      L (s+2) hR (fun f _=>hV f) (by
        intro f _ W
        let FF := ends f W
        exact (card_le_card (fun y hy=>mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩)).trans
          (hR FF.1.1 FF.1.2)) hQ
    dsimp [F,B]
    have H : ((degreeGateHostActualRepeatedInventory N s A Q P₀ x P S ends G).card:ℝ) ≤
        (R G).card*((L:ℝ)^(Q.count .fresh+1)*(s+2)) := by exact_mod_cast hC
    simpa only [mul_comm] using H
  refine (degree_gate_guarded_mean_mono_terminal A good F (fun G=>B*(R G).card) h 0
    (physicalCompleteGraph N) hPoint).trans ?_
  rw [guardedHostMean_mul]
  exact mul_le_mul_of_nonneg_left (hM h hh s P₀ x hx hX hAbsent hSize) hB

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

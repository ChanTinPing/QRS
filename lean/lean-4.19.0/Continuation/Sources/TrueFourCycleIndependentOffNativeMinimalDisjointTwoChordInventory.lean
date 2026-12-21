module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoChordRead
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

def offNativeActualMultiRepeatTwoChordInventory (N s J : ℕ) (A : Finset Offer)
    (Q : List DegreeGateCompletionSlot) (P₀ : ℕ→Option (ℕ×Bool)) (x y : Edge)
    (P : DegreeGatePlanLabels N s→List ℕ→Edge) (S : DegreeGatePlanLabels N s→List ℕ)
    (mark : DegreeGatePlanLabels N s→List ℕ→Finset Offer) (G : Graph) :=
  (offNativeTwoChordPaidPrefixRoster (N:=N) (s:=s) P₀ x y G).biUnion fun f =>
    let V := (univ : Finset (Fin (s+2))).image fun j=>(f j).val
    (degreeGateCompletionWords (offNativeDynamicRepeatNext (liveProposals A G) (P f) V J) Q (S f)).biUnion
      fun W=>(mark f W).image fun τ=>(f,W,τ)

/-- Real stopped count for both old attachments on the same paid
prefix, followed by any finite dynamic pin schedule. Marker width
can be 1 (unequal focuses) or the actual row cap (equal). -/
theorem off_native_actual_multi_repeat_two_chord_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
    ∀ s J : ℕ,∀ P₀ : ℕ→Option (ℕ×Bool),∀ x y : Edge,
    x.1<x.2 → y.1<y.2 → x.2<s+2 → y.2<s+2 → x≠y →
    x∉degreeGateSlotTemplate (degreeGateSymbolicParents P₀ s) →
    y∉degreeGateSlotTemplate (degreeGateSymbolicParents P₀ s) →
    (3+2*(s:ℝ))≤K*(Real.log (N:ℝ))^2 →
    ∀ L B : ℕ,(1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) i≤L →
    ∀ (Q : List DegreeGateCompletionSlot) (P : DegreeGatePlanLabels N s→List ℕ→Edge)
      (S : DegreeGatePlanLabels N s→List ℕ) (mark : Graph→DegreeGatePlanLabels N s→List ℕ→Finset Offer),
    (∀ G,t4ActualGood N a i G→∀ f W,(mark G f W).card≤B) →
    let p := degreeAuxMass N i/degreeAuxMass N 0
    guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
      (fun G=>((offNativeActualMultiRepeatTwoChordInventory N s J (physicalCompleteOffers N)
        Q P₀ x y P S (mark G) G).card:ℝ)) i 0 (physicalCompleteGraph N)≤
      ((L:ℝ)^(Q.count .fresh)*((s+2+J:ℕ):ℝ)^(Q.count .repeated)*(B:ℝ))*
        ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^3*((N:ℝ)*p^2)^s) := by
  filter_upwards [off_native_actual_two_chord_prefix_mean hc hca hcw hcm K] with N hPlan
  intro i hi s J P₀ x y hx hy hx2 hy2 hNe hAbsent hAbsentY hSize L B hL Q P S mark hMark p
  let A := physicalCompleteOffers N
  let ok := t4ActualGood N a
  let R (G : Graph) := offNativeTwoChordPaidPrefixRoster (N:=N) (s:=s) P₀ x y G
  let C : ℝ := (L:ℝ)^(Q.count .fresh)*((s+2+J:ℕ):ℝ)^(Q.count .repeated)*(B:ℝ)
  have hC : 0≤C := by unfold C; positivity
  refine (degree_gate_guarded_mean_mono_terminal A ok _ (fun G=>C*(R G).card)
    i 0 (physicalCompleteGraph N) ?_).trans ?_
  · intro G hG
    have hRow := degree_gate_native_host_row_bound N a i L G (by simpa [ok] using hG) hL
    have hCap (f : DegreeGatePlanLabels N s) :
        (((univ : Finset (Fin (s+2))).image fun j=>(f j).val).card)≤s+2 := by
      simpa using (card_image_le (s:=(univ : Finset (Fin (s+2)))) (f:=fun j=>(f j).val))
    have hCard : (offNativeActualMultiRepeatTwoChordInventory N s J A Q P₀ x y P S (mark G) G).card ≤
        (R G).card*(L^(Q.count .fresh)*(s+2+J)^(Q.count .repeated)*B) := by
      unfold offNativeActualMultiRepeatTwoChordInventory
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _f∈R G,(L^(Q.count .fresh)*(s+2+J)^(Q.count .repeated)*B) := by
          apply Finset.sum_le_sum
          intro f hf
          apply Finset.card_biUnion_le.trans
          refine (Finset.sum_le_sum fun W _=>(Finset.card_image_le (s:=mark G f W)).trans (hMark G (by simpa [ok] using hG) f W)).trans ?_
          simp only [Finset.sum_const,nsmul_eq_mul]
          exact Nat.mul_le_mul_right B (off_native_dynamic_repeat_completion_card
            (liveProposals A G) (P f) (univ.image fun j : Fin (s+2)=>(f j).val)
            J L (s+2) (hCap f) hRow (S f) Q)
        _ = _ := by simp
    have hCard' : ((offNativeActualMultiRepeatTwoChordInventory N s J A Q P₀ x y P S (mark G) G).card:ℝ)≤
        (R G).card*C := by unfold C; exact_mod_cast hCard
    simpa only [mul_comm] using hCard'
  · rw [guardedHostMean_mul]
    exact mul_le_mul_of_nonneg_left (hPlan i hi s P₀ x y hx hy hx2 hy2 hNe hAbsent hAbsentY hSize) hC

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostSectorMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped Classical BigOperators Topology
noncomputable section

theorem degree_gate_repeat_prefix_card_lt (l r k : ℕ)
    (j : DegreeGateRepeatPattern l r k) (hj : j∈degreeGateRepeatPatterns l r k) :
    (degreeGateEarlierForkSlots l j.1.val j.2.1.val k).card < l+(r-k) := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hj
  have hS : degreeGateEarlierForkSlots l j.1.val j.2.1.val k ⊂ range (l+(r-k)) := by
    apply ssubset_iff_subset_ne.mpr
    exact ⟨h₂,fun h => h₁ (h.symm ▸ mem_range.mpr j.2.2.isLt)⟩
  simpa using card_lt_card hS

theorem degree_gate_repeated_sector_guarded_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ lowerCommonSteps N, ∀ l r k : ℕ,
      ∀ D : DegreeGateForkPlanCode k (l-k) (r-k),
      ∀ j : DegreeGateRepeatPattern l r k, j∈degreeGateRepeatPatterns l r k →
      let u := l+(r-k)
      (2+2*(u:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ L : ℕ, (1+(N:ℝ)^(-a))*wheelCutDensity N (lowerCommonM₀ N) h≤L →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      (N:ℝ)*p^2 ≤ L →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => ((degreeGateRepeatedSectorImage N (physicalCompleteOffers N) G l r k j.1.val
          j.2.1.val j.2.2.val D).card:ℝ)) h 0 (physicalCompleteGraph N) ≤
        ((u:ℝ)+2)^3 * ((1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*(L:ℝ)^u) := by
  filter_upwards [degree_gate_host_actual_repeated_inventory_mean hc hca hcw hcm K] with N hM
  intro h hh l r k D j hj u hSize L hL p hpL
  let R := degreeGateEarlierForkSlots l j.1.val j.2.1.val k
  let s := R.card
  have hs : s<u := degree_gate_repeat_prefix_card_lt l r k j hj
  let A := physicalCompleteOffers N
  let good := t4ActualGood N a
  let Z := degreeGateRepeatSchedule u j.2.2.val R
  let P := degreeGateReindexPlan (degreeGateForkPlan k (l-k) (r-k) D) Z
  let E := degreeGateCountDecodedEnds (N:=N) (s:=s) A l r k (degreeGateForkBit D) D.2 Z
  let Q := degreeGateHostRepeatedTail (u-s-1)
  let X := degreeGateHostChordSlots s P
  let F := fun x H => degreeGateHostActualRepeatedInventory N s A Q P x
    (degreeGateCountReplayParent P) degreeGateCountPrefix E H
  let decode := fun (_ : Edge) (z : DegreeGatePlanLabels N s × List ℕ × Offer) =>
    degreeGateCountDecode A l r k (degreeGateForkBit D) D.2 Z z.1 z.2.1 z.2.2
  let B := (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2
  have hB : 0≤B := by dsimp [B]; positivity
  have hPow : (L:ℝ)^(u-s) * ((N:ℝ)*p^2)^s ≤ (L:ℝ)^u := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpL _) (by positivity)).trans_eq ?_
    rw [←pow_add,Nat.sub_add_cancel hs.le]
  let bnd := ((u:ℝ)+2)*(B*(L:ℝ)^u)
  have hbnd : 0≤bnd := by dsimp [bnd]; positivity
  have H := degree_gate_guarded_mean_image_union A good (physicalCompleteGraph N) h 0 X F decode
  refine H.trans ?_
  calc
    _ ≤ ∑ x∈X, bnd := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hX,hN,hAbsent⟩ := (degree_gate_host_chord_slots_mem s P x).mp hx
      have hS : 2+2*(s:ℝ) ≤ K*(Real.log (N:ℝ))^2 := by
        have he : (s:ℝ) ≤ u := by exact_mod_cast hs.le
        linarith
      have hC := hM h hh s P x hX hN hAbsent hS L hL Q (degreeGateCountReplayParent P)
        degreeGateCountPrefix E (degree_gate_host_repeated_tail_count _)
      have hPowQ : Q.count .fresh+1=u-s := by
        dsimp [Q]
        rw [degree_gate_host_fresh_tail_count]
        omega
      rw [hPowQ] at hC
      refine hC.trans ?_
      have hs' : (s:ℝ)+2 ≤ (u:ℝ)+2 := by exact_mod_cast Nat.add_le_add_right hs.le 2
      dsimp [bnd,B] at *
      have hR := mul_le_mul_of_nonneg_left hPow hB
      have hT := mul_le_mul hs' hR (by positivity) (by positivity)
      convert hT using 1; ring
    _ = (X.card:ℝ)*bnd := by simp
    _ ≤ _ := by
      have hx : (X.card:ℝ) ≤ ((u:ℝ)+2)^2 := by
        have H := (degree_gate_host_chord_slots_card s P).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hs.le 2) 2)
        exact_mod_cast H
      refine (mul_le_mul_of_nonneg_right hx hbnd).trans_eq ?_
      dsimp [bnd,B]
      ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

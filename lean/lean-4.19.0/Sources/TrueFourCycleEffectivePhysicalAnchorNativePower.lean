module

public import TrueFourCycleEffectivePhysicalRatioDyson
public import TrueFourCycleEffectivePhysicalLinkPower
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPrefixSemigroup
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1500000 in
theorem effective_native_anchor_power_of_strong_prefix {a : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ g,
      t4ActualGood N a i g →
      let T := liveProposals (physicalCompleteOffers N) g
      let hT : ∀ t∈T,Eligible g t := fun _ ht=>(mem_filter.mp ht).2
      let D := wheelCutDensity N (lowerCommonM₀ N) i
      ∀ u : GraphVertex g,
        ‖localLinkDiscrepancy (physicalTransition g T hT D) (graphLeft g) (graphRight g) u‖ ≤
          (N:ℝ)^(-a)+(N:ℝ)^(-(a/(8*((2^(37:ℕ):ℕ):ℝ)))) := by
  let j := 36
  have hBase := eventually_wheels_to_local_link_power j (show 0<a/4 by linarith) haε
    (by norm_num [j]) (by norm_num [j,sharedCutEta])
  filter_upwards [hBase,eventually_ge_atTop (12:ℕ)] with N hB hN
  intro i hi G hG T hT D u
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hD := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hDpos : 0<D := (Real.rpow_pos_of_pos (by linarith) _).trans_le hD.2.2.1
  have hGeo := complete_accepted_geometry hG.1.1.2.1
  have hSort (x : Edge) (hx : x∈G.toFinset) : x.1<x.2 := (hGeo.2.2 x (List.mem_toFinset.mp hx)).1
  have hBounds (x : Edge) (hx : x∈G.toFinset) : x.2<N := (hGeo.2.2 x (List.mem_toFinset.mp hx)).2
  have hδ : (N:ℝ)^(-a)≤(N:ℝ)^(-(a/4)) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hη : (N:ℝ)^(-a/4)≤(N:ℝ)^(-(a/4)) := by rw [neg_div]
  have hη1 : (N:ℝ)^(-a/4)≤1 := by
    rw [←Real.rpow_zero (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hWheel := hG.2.resolve_left (not_lt_of_ge hi)
  have hEqR : sharedWheelOrder=2^(j+1) := by norm_num [sharedWheelOrder,j]
  have hJ₀ : 3≤2^(j+1) := by norm_num [j]
  have hWsmall (x : GraphVertex G) (b : ℕ) (hb : b+3<2^(j+1)) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding N b x.1)) wheelRequired G).card:ℝ)
        ≤ 2*D^(b+3) := by
    have hI : b≤sharedWheelOrder-3 := by rw [hEqR]; omega
    have hW := hWheel ⟨x.1,graphVertex_lt_of_bounded hSort hBounds x⟩ b hI
    exact hW.le.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hDpos.le _))
  have hWfull (x : GraphVertex G) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding N (2^(j+1)-3) x.1)) wheelRequired G).card:ℝ)
        ≤ (1+(N:ℝ)^(-a/4))*D^(2^(j+1)) := by
    have hW := hWheel ⟨x.1,graphVertex_lt_of_bounded hSort hBounds x⟩ (2^(j+1)-3)
      (by rw [hEqR])
    simpa only [Nat.sub_add_cancel hJ₀] using hW.le
  have hTL : ∀ t ∈ T.toList.toFinset, Eligible G t :=
    fun t ht => hT t (by simpa only [Finset.toList_toFinset] using ht)
  have hBS := hB G T.toList hTL D ((N:ℝ)^(-a)) ((N:ℝ)^(-a/4))
    hD.2.2.1 hD.2.2.2 (Real.rpow_nonneg (by linarith) _) hδ hη
  simp only [Finset.toList_toFinset] at hBS
  have h := hBS (degree_gate_complete_pool_of_geometry N G (fun e he => hBounds e (List.mem_toFinset.mpr he)))
    hSort hBounds hG.1.1.2.2 hWsmall hWfull u
  refine h.trans_eq ?_
  rw [show a/4/(2*((2^(j+1):ℕ):ℝ))=a/(8*((2^(37:ℕ):ℕ):ℝ)) by dsimp [j]; ring]

#print axioms effective_native_anchor_power_of_strong_prefix
end
end JSP960.TrueFourCycle

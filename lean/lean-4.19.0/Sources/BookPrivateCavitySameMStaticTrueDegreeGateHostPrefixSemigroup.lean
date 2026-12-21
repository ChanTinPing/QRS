module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualCal
public import BookPrivateCavityIntegerSemigroup
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set NormedSpace JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

theorem degree_gate_complete_pool_of_geometry (N : ℕ) (G : Graph)
    (hBound : ∀ e∈G,e.2<N) : ∀ t,Eligible G t → t∈liveProposals (physicalCompleteOffers N) G := by
  intro t ht
  apply mem_filter.mpr
  refine ⟨mem_physicalCompleteOffers.mpr ?_,ht⟩
  have hC := hBound (t.b,t.c) ht.2.1
  have hb := t.ab
  have hc := t.bc
  intro v hv
  simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton] at hv
  apply Finset.mem_range.mpr
  rcases hv with rfl|rfl|rfl <;> omega

set_option maxHeartbeats 900000 in
theorem degree_gate_actual_prefix_semigroup {a v : ℝ} (ha : 0<a) (hv : 0<v)
    (haε : a/4≤2*sharedCutEta) :
    ∀ᶠ N : ℕ in atTop,∀ i ≤ lowerCommonSteps N,∀ G,
      t4ActualGood N a i G →
      let T := liveProposals (physicalCompleteOffers N) G
      let hT : ∀ t∈T,Eligible G t := fun _ ht=>(mem_filter.mp ht).2
      let D := wheelCutDensity N (lowerCommonM₀ N) i
      ∀ (_w : CutEdge G),∀ t∈Set.Icc 0 (degreeGateNormHorizon D),
        ‖exp ℝ ((-t) • physicalTransition G T hT D)‖ ≤ (N:ℝ)^v := by
  let j := 36
  let γ := (a/4)/(2*((2^(j+1):ℕ):ℝ))
  have hγ : 0<γ := by dsimp [γ]; positivity
  obtain ⟨k,hk⟩ := exists_nat_ge ((8:ℝ)/γ)
  have hk' : 8≤γ*(k:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hγ).mp hk
  have hBase := eventually_wheels_to_semigroup j k (show 0<a/4 by linarith) hv haε
    (by norm_num [j]) (by norm_num [j,sharedCutEta]) hk'
  filter_upwards [hBase,eventually_ge_atTop (12:ℕ)] with N hB hN
  intro i hi G hG T hT D e t ht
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
  have hWsmall (u : GraphVertex G) (b : ℕ) (hb : b+3<2^(j+1)) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding N b u.1)) wheelRequired G).card:ℝ)
        ≤ 2*D^(b+3) := by
    have hI : b≤sharedWheelOrder-3 := by rw [hEqR]; omega
    have hW := hWheel ⟨u.1,graphVertex_lt_of_bounded hSort hBounds u⟩ b hI
    exact hW.le.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hDpos.le _))
  have hWfull (u : GraphVertex G) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding N (2^(j+1)-3) u.1)) wheelRequired G).card:ℝ)
        ≤ (1+(N:ℝ)^(-a/4))*D^(2^(j+1)) := by
    have hW := hWheel ⟨u.1,graphVertex_lt_of_bounded hSort hBounds u⟩ (2^(j+1)-3)
      (by rw [hEqR])
    simpa only [Nat.sub_add_cancel hJ₀] using hW.le
  have ht' : t∈Set.Icc 0 (normalizedFinalTime D) := ht
  have hTL : ∀ t ∈ T.toList.toFinset, Eligible G t :=
    fun t ht => hT t (by simpa only [Finset.toList_toFinset] using ht)
  have hBS := hB G T.toList hTL D ((N:ℝ)^(-a)) ((N:ℝ)^(-a/4))
    hD.2.2.1 hD.2.2.2 (Real.rpow_nonneg (by linarith) _) hδ hη
  simp only [Finset.toList_toFinset] at hBS
  exact hBS (degree_gate_complete_pool_of_geometry N G (fun e he => hBounds e (List.mem_toFinset.mpr he)))
    hSort hBounds hG.1.1.2.2 hWsmall hWfull e t ht'

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

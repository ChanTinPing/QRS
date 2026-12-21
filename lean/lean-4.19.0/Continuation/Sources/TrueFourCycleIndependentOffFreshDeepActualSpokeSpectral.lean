module

public import TrueFourCycleIndependentOffFreshActualLinkRowGuard
public import TrueFourCycleIndependentOffSameCutStoppedGate
public import TrueFourCycleEffectivePhysicalLinkPower
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix Filter NormedSpace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Matrix Topology
noncomputable section

/-- Physical spectral power at the same enhanced stopped prefix as
the moving row estimate, not at a separate thinner host. The
spectral exponent is small but fixed and used only for a fixed
mixing power; the sharper row error is kept separately. -/
theorem off_fresh_deep_actual_spoke_spectral :
    ∀ᶠ N : ℕ in atTop,∀ i G,offDeepWheelGood N i G →
    let h := sharedBFLD N i
    let γ := offDeepA/(8*((2^(offDeepJ+1):ℕ):ℝ))
    ∀ (u : GraphVertex G) (x : effectivePhysicalSpoke G u→ℝ),
      vectorTwoNorm ((effectivePhysicalLink G u h-flatLinkMatrix) *ᵥ x)≤
        ((N:ℝ)^(-offDeepA)+(N:ℝ)^(-γ))*vectorTwoNorm x := by
  have hBase := eventually_wheels_to_local_link_power offDeepJ
    (show 0<offDeepA/4 by norm_num [offDeepA])
    (show offDeepA/4≤2*offDeepEta by norm_num [offDeepA,offDeepEta])
    (by norm_num [offDeepJ])
    (show 1≤(2*offDeepEta)*((2^offDeepJ-1:ℕ):ℝ) by norm_num [offDeepEta,offDeepJ])
  filter_upwards [hBase,eventually_ge_atTop (12:ℕ)] with N hB hN
  intro i G hG h γ u x
  obtain ⟨⟨hRows,hStripe⟩,hW⟩ := hG
  have hi : i≤actualCut offDeepEta N := hStripe.1
  let T := liveProposals (physicalCompleteOffers N) G
  let hT : ∀ t∈T,Eligible G t := fun _ ht=>(Finset.mem_filter.mp ht).2
  let D := wheelCutDensity N (lowerCommonM₀ N) i
  have hDEq : h=D := by
    change sharedBFLD N i = wheelCutDensity N (lowerCommonM₀ N) i
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hD := wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
    (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi
  have hDpos : 0<D := (Real.rpow_pos_of_pos (by linarith) _).trans_le hD.2.2.1
  have hGeo := complete_accepted_geometry hRows.2.1
  have hSort (e : Edge) (he : e∈G.toFinset) : e.1<e.2 := (hGeo.2.2 e (List.mem_toFinset.mp he)).1
  have hBounds (e : Edge) (he : e∈G.toFinset) : e.2<N := (hGeo.2.2 e (List.mem_toFinset.mp he)).2
  have hδ : (N:ℝ)^(-offDeepA)≤(N:ℝ)^(-(offDeepA/4)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [offDeepA])
  have hη : (N:ℝ)^(-offDeepA/4)≤(N:ℝ)^(-(offDeepA/4)) := by rw [neg_div]
  have hη1 : (N:ℝ)^(-offDeepA/4)≤1 := by
    rw [←Real.rpow_zero (N:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [offDeepA])
  have hWheel := hW.resolve_left (not_lt_of_ge hi)
  have hWsmall (w : GraphVertex G) (b : ℕ) (hb : b+3<2^(offDeepJ+1)) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding N b w.1)) wheelRequired G).card:ℝ) ≤
        2*D^(b+3) := by
    have hI : b≤2^(offDeepJ+1)-3 := by omega
    have hTrace := hWheel ⟨w.1,graphVertex_lt_of_bounded hSort hBounds w⟩ b hI
    exact hTrace.le.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hDpos.le _))
  have hWfull (w : GraphVertex G) :
      ((motifLive (Finset.univ : Finset (WheelEmbedding N (2^(offDeepJ+1)-3) w.1))
        wheelRequired G).card:ℝ) ≤(1+(N:ℝ)^(-offDeepA/4))*D^(2^(offDeepJ+1)) := by
    have hTrace := hWheel ⟨w.1,graphVertex_lt_of_bounded hSort hBounds w⟩ (2^(offDeepJ+1)-3) le_rfl
    simpa only [Nat.sub_add_cancel (show 3≤2^(offDeepJ+1) by norm_num [offDeepJ])]
      using hTrace.le
  have hPool := degree_gate_complete_pool_of_geometry N G (fun e he => hBounds e (List.mem_toFinset.mpr he))
  have hTL : ∀ τ∈T.toList.toFinset,Eligible G τ := by
    simpa only [Finset.toList_toFinset] using hT
  have hBS := hB G T.toList hTL D ((N:ℝ)^(-offDeepA)) ((N:ℝ)^(-offDeepA/4))
    hD.2.2.1 hD.2.2.2 (Real.rpow_nonneg (by linarith) _) hδ hη
  simp only [Finset.toList_toFinset] at hBS
  have hSpec := hBS hPool hSort hBounds hRows.2.2 hWsmall hWfull u
  have hC := effective_physical_star_discrepancy G T hT hPool hSort D u x
  rw [hDEq]
  refine hC.trans (mul_le_mul_of_nonneg_right ?_ (by unfold vectorTwoNorm; positivity))
  have hExp : -γ=-(offDeepA/4/(2*((2^(offDeepJ+1):ℕ):ℝ))) := by
    dsimp [γ]
    ring
  rw [hExp]
  exact hSpec

#print axioms off_fresh_deep_actual_spoke_spectral
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

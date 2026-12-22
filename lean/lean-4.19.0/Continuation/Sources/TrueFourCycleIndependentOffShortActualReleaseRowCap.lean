module

public import TrueFourCycleIndependentOffShortActualReleaseGuardWidth
public import TrueFourCycleIndependentOffShortLocalPortPhysicalCardCap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

theorem off_short_release_actual_trunk_row {N : ℕ} (hN : 12≤N) (i : ℕ) (G : Graph)
    (hg : offShortReleaseGood N i G) :
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let ζ := offShortReleaseStripe N i
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    ∀ e : CutEdge G,h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
      if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e then (1:ℝ) else 0)≤2*(1+ζ) := by
  intro h ζ T hw e
  have hEq : sharedBFLD N i=h := by
    unfold h
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hPos : 0<h := by
    have hCut := wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hg.1.1.2.1
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hCut.2.2.1
  have hNorm := off_portable_catalogue_normalized_row G hN (show 3≤offDeepM by norm_num [offDeepM])
    (show 0≤offDeepEta by norm_num [offDeepEta]) (show offDeepEta≤1/2 by norm_num [offDeepEta])
    (show 1/(offDeepM:ℝ)≤offDeepEta by norm_num [offDeepM,offDeepEta]) hg.1.1.2 e
  rw [hEq] at hNorm
  have hExits (τ : CutFace T) :
      (∑ j : CutEdge G,if e∈physicalFace G T hw τ ∧
        j∈physicalFace G T hw τ ∧ j≠e then (1:ℝ) else 0) =
      if e.val∈faceEdges τ.val then 2 else 0 := by
    by_cases he : e∈physicalFace G T hw τ
    · have hv : e.val∈faceEdges τ.val := (mem_physicalFace G T hw τ e).mp he
      simp only [he,hv,true_and,ite_true,←Finset.sum_filter]
      have hF : (Finset.univ.filter (fun j=>j∈physicalFace G T hw τ ∧ j≠e))=
          (physicalFace G T hw τ).erase e := by
        ext j; simp [and_comm]
      rw [hF]
      simp [Finset.card_erase_of_mem he,physicalFace_card G T hw τ]
    · have hv : e.val∉faceEdges τ.val := fun hv=>he ((mem_physicalFace G T hw τ e).mpr hv)
      simp [he,hv]
  rw [degree_gate_physical_offers_card_exact] at hNorm
  have hCard : (∑ τ : CutFace T,if e.val∈faceEdges τ.val then (2:ℝ) else 0) =
      2*((edgeHitChoices T e.val).card:ℝ) := by
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
    have hMap : ((Finset.univ.filter (fun τ : CutFace T=>e.val∈faceEdges τ.val)).map
        (⟨Subtype.val,Subtype.val_injective⟩ : CutFace T↪Offer))=edgeHitChoices T e.val := by
      ext τ
      simp [edgeHitChoices,mem_faceEdges,and_comm]
    rw [←hMap,Finset.card_map]
    ring
  simp_rw [hExits]
  rw [hCard,inv_mul_eq_div,mul_div_assoc]
  have hLower : -ζ ≤ 1 - ((edgeHitChoices T e.val).card:ℝ)/h := (abs_le.mp hNorm).1
  exact mul_le_mul_of_nonneg_left (by linarith only [hLower]) (by norm_num)

theorem off_short_release_actual_old_cap
    (N d L : ℕ) (G : Graph) (base : Offer) (a b : ℕ) (ha : a≤L) (hb : b≤L)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) :
    (offShortActualLocalStart N d a b G p).2.card+offShortReleaseCutoff L N≤
      offShortReleaseOldCap L N := by
  have hCap := off_short_local_port_physical_card_cap N d a b G base p
  obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp p.property
  obtain ⟨⟨u,v⟩,hM,hz⟩ := Finset.mem_image.mp hx
  obtain ⟨_,_,_,hu,hv,_⟩ := Finset.mem_filter.mp hM
  have hu' : p.val.2.1.1.length=a+1 := by rw [←hz]; exact hu
  have hv' : p.val.2.1.2.length=b+1 := by rw [←hz]; exact hv
  change (offNativePairFootprint p.val.1 p.val.2.1.1 p.val.2.1.2).card+
      offShortReleaseCutoff L N≤3+2*L+offShortReleaseCutoff L N
  omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

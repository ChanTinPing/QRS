module

public import TrueFourCycleIndependentOffShortDecodedActualChartData
public import TrueFourCycleIndependentOffShortRerootActualPair
public import TrueFourCycleIndependentOffActualRosterEndpoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Recover the full and rerooted formal supports simultaneously from one
entry of the original native roster. Keep the two local exposing
addresses tied to the exact chart and paint in the defect equation. -/
theorem off_short_original_native_marked_full_local_atlas
    (N d l r k : ℕ) (G : Graph) (base : Offer)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d l r (k+1) G)
    (hSort : ∀ e : CutEdge G,e.val.1≤e.val.2) :
    let T := liveProposals (physicalCompleteOffers N) G
    let J := offNativeSelectedMarkLift N d l r (k+1) G base z hz
    let C := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
    ∃ (P : OffShortRawParts) (Q : OffShortNativeFootprintData G T),
      P.earlier.length=k ∧ P.leftWord=z.2.1.1 ∧ P.rightWord=z.2.1.2 ∧
      Q.full=offShortFormalPairSupport C hs J.t J.u J.ht J.hu ∧ Q.fullPaint=C.φ ∧
      Q.back.length=k ∧ Q.start.1.val=degreeGateWordEnd z.1 P.earlier ∧
      degreeGateAllowedWord T z.1 none P.earlier ∧
      let f := degreeGateWordEnd z.1 P.earlier
      let j := d-P.earlier.length
      let D := degreeGateLayers T (degreeGateCoverStart f.1 f.2 base) j
      let hD := degree_gate_tree_layers T _ (degree_gate_tree_start f.1 f.2 base) j
      ∃ (x y : Offer) (hx : x∈D.roster) (hy : y∈D.roster),
        Q.local=offShortFormalPairSupport D hD x y hx hy ∧ Q.localPaint=D.φ ∧
        degreeGateOfferAddress D hD x hx=((P.terminal,P.leftStart)::P.left,z.2.2) ∧
        degreeGateOfferAddress D hD y hy=((P.terminal,P.rightStart)::P.right,z.2.2) ∧
        (∀ i,DegreeGateSharedIndex ((P.terminal,P.leftStart)::P.left)
          ((P.terminal,P.rightStart)::P.right) i↔i<1) := by
  intro T J C hs
  obtain ⟨e,he,hX⟩ := mem_biUnion.mp hz
  obtain ⟨⟨m,n⟩,hmn,hObj⟩ := mem_image.mp hX
  obtain ⟨hR,hn,ht,_,_,hCut⟩ := mem_filter.mp hmn
  obtain ⟨hmR,hnR⟩ := mem_product.mp hR
  have hRoot : e=z.1 := congrArg Prod.fst hObj
  have hLeft : m.1=z.2.1.1 := congrArg (fun o : DegreeGateHostMarkedObject=>o.2.1.1) hObj
  have hRight : n.1=z.2.1.2 := congrArg (fun o : DegreeGateHostMarkedObject=>o.2.1.2) hObj
  have hType : m.2=z.2.2 := congrArg (fun o : DegreeGateHostMarkedObject=>o.2.2) hObj
  have hBoth : ∀ i,DegreeGateSharedIndex z.2.1.1 z.2.1.2 i↔i<k+1 := by
    simpa only [hLeft,hRight] using hCut
  have hWA : DegreeGateWordOfferOK T z.1 d z.2.1.1 z.2.2 := by
    have h := (degree_gate_direct_roster_spec T d e none m.1 m.2).mp hmR
    rw [hRoot,hLeft,hType] at h
    exact h
  have hVA : DegreeGateWordOfferOK T z.1 d z.2.1.2 z.2.2 := by
    have h := (degree_gate_direct_roster_spec T d e none n.1 n.2).mp hnR
    rw [hRoot,hRight,←ht,hType] at h
    exact h
  have hNe : z.2.1.1≠z.2.1.2 := by
    intro h
    exact hn (Prod.ext (hLeft.trans (h.trans hRight.symm)) ht)
  have heG : z.1∈G.toFinset := List.mem_toFinset.mpr (hRoot ▸ (mem_filter.mp he).2)
  let E : CutEdge G := ⟨z.1,heG⟩
  have hEndSort (W : DegreeGateWord) (hA : degreeGateAllowedWord T z.1 none W) :
      (degreeGateWordEnd z.1 W).1≤(degreeGateWordEnd z.1 W).2 := by
    obtain ⟨D,f,_,_,hf⟩ := off_native_actual_forward_decorate G T
      (fun _ h=>(mem_filter.mp h).2) W E none hA
    rw [←hf]
    exact hSort f
  obtain ⟨P,hLen,hW,hV,Q⟩ := off_short_reroot_native_pair T z.1 d k base z.2.2
    z.2.1.1 z.2.1.2 ((hBoth k).mpr (by omega)) hWA hVA hNe hEndSort
  have hCutP : offShortOriginalAdmitted T z.1 d k z.2.2 P.leftWord P.rightWord := by
    rw [hW,hV]
    exact ⟨hWA,hVA,hBoth⟩
  have hA := (off_short_exact_pair_admission_iff T z.1 d z.2.2 P).mp (by
    simpa only [offShortOriginalAdmitted,hLen] using hCutP)
  -- The chosen full chart is J; Q gives the two already rerooted local
  -- marks with the exact resource addresses. Build the footprint using
  -- off_short_decoded_actual_chart_data.
  dsimp only at Q
  obtain ⟨x,y,hx,hy,_,hXA,hYA⟩ := Q
  let f := degreeGateWordEnd z.1 P.earlier
  let j := d-P.earlier.length
  let D := degreeGateLayers T (degreeGateCoverStart f.1 f.2 base) j
  let hD := degree_gate_tree_layers T _ (degree_gate_tree_start f.1 f.2 base) j
  have hTyped (a b n : ℕ) : degreeGateTyped (degreeGateLayers T (degreeGateCoverStart a b base) n) T :=
    degree_gate_layers_typed (degreeGateCoverStart a b base) T (by simp [degreeGateTyped,degreeGateCoverStart]) n
  have hPaint (a b n : ℕ) :
      degreeGatePaintEdge (degreeGateLayers T (degreeGateCoverStart a b base) n).φ (0,1)=canonicalEdge a b := by
    have h0 := (degree_gate_layers_extends (degreeGateCoverStart a b base) T (Nat.zero_le n)).φ_eq 0 (by change 0<2; decide)
    have h1 := (degree_gate_layers_extends (degreeGateCoverStart a b base) T (Nat.zero_le n)).φ_eq 1 (by change 1<2; decide)
    unfold degreeGatePaintEdge
    rw [h0,h1]
    rfl
  have hFsort : f.1≤f.2 := hEndSort P.earlier hA.1
  have hzSort : z.1.1≤z.1.2 := hSort E
  have hRootC : degreeGatePaintEdge C.φ (0,1)=z.1 := by
    rw [hPaint]
    exact Prod.ext (min_eq_left hzSort) (max_eq_right hzSort)
  have hRootD : degreeGatePaintEdge D.φ (0,1)=f := by
    rw [hPaint]
    exact Prod.ext (min_eq_left hFsort) (max_eq_right hFsort)
  let W := (P.terminal,P.leftStart)::P.left
  let V := (P.terminal,P.rightStart)::P.right
  have hCatW : P.earlier++W=z.2.1.1 := by simpa [W,OffShortRawParts.leftWord,List.append_assoc] using hW
  have hCatV : P.earlier++V=z.2.1.2 := by simpa [V,OffShortRawParts.rightWord,List.append_assoc] using hV
  have hLocalCut : ∀ i,DegreeGateSharedIndex W V i↔i<1 := by
    intro i
    constructor
    · intro h
      by_contra! hi
      have hh := eq_or_lt_of_le hi
      rcases hh with hh|hh
      · exact hA.2.2.2.2 (hh.symm ▸ h)
      · exact hA.2.2.2.2 (degree_gate_shared_index_mono _ _ 1 i hh h)
    · intro h
      have hi : i=0 := by omega
      subst i
      exact ⟨by simp [W],by simp [V],rfl⟩
  obtain ⟨B,hFull,hLocal,hPaintC,hPaintD,hLength,hStart,_⟩ :=
    off_short_decoded_actual_chart_data (fun _ h=>(mem_filter.mp h).2) hSort E P.earlier W V
      hA.1 (by simp [W]) hA.2.2.1.1 C D hs hD
      (degree_gate_unique_top_layers T _ _ base d) (degree_gate_unique_top_layers T _ _ base j)
      (hTyped _ _ _) (hTyped _ _ _) J.t J.u x y J.ht J.hu hx hy
      hRootC hRootD
      ((congrArg Prod.fst J.addrLeft).trans hCatW.symm)
      ((congrArg Prod.fst J.addrRight).trans hCatV.symm)
      (congrArg Prod.fst hXA) (congrArg Prod.fst hYA)
      (by simpa only [hCatW,hCatV,hLen] using hBoth) hLocalCut
  exact ⟨P,B,hLen,hW,hV,hFull,hPaintC,hLength.trans hLen,hStart,hA.1,x,y,hx,hy,hLocal,hPaintD,hXA,hYA,hLocalCut⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

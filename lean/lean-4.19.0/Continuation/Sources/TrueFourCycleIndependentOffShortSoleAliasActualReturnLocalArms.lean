module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldSelectedFieldsBound
public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRelativeCell
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Read both literal local arms of either selected original return type.
The embedded calls in the proof keep all formal and physical roles
on the same rerooted atlas; no synthetic recoding is selected. -/
theorem off_short_actual_return_selected_local_arms
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortActualOldSelected N d k a b L B G base shared ∨
      z∈offShortActualFreshSelected N d k a b L B G base shared) :
    let T := liveProposals (physicalCompleteOffers N) G
    ∃ (P : OffShortRawParts),
      P.earlier.length=k ∧ P.leftWord=z.2.1.1 ∧ P.rightWord=z.2.1.2 ∧
      degreeGateAllowedWord T z.1 none P.earlier ∧
      decide (P.leftStart=P.rightStart)=shared ∧
      let j := d-P.earlier.length
      let f := degreeGateWordEnd z.1 P.earlier
      let C := degreeGateLayers T (degreeGateCoverStart f.1 f.2 base) j
      let hs := degree_gate_tree_layers T _ (degree_gate_tree_start f.1 f.2 base) j
      ∃ (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster),
      ∃ (x : ℕ) (s s' : Edge) (W V : List (Offer×Edge)),
        let U := offShortFormalPairSupport C hs t u ht hu
        let y := offShortFormalOther x (degreeGateBirthParent t)
        let y' := offShortFormalOther x (degreeGateBirthParent u)
        degreeGateOfferAddress C hs t ht=((P.terminal,P.leftStart)::P.left,z.2.2) ∧
        degreeGateOfferAddress C hs u hu=((P.terminal,P.rightStart)::P.right,z.2.2) ∧
        (∀ i,DegreeGateSharedIndex ((P.terminal,P.leftStart)::P.left)
          ((P.terminal,P.rightStart)::P.right) i↔i<1) ∧
        U.card-(U.image C.φ).card=1 ∧
        x∈U ∧ y∈U ∧ y'∈U ∧ y≠y' ∧ C.φ y=C.φ y' ∧ C.φ x≠C.φ y ∧
        OffShortAtlasArm C s W (degreeGateBirthParent t) ∧
        OffShortAtlasArm C s' V (degreeGateBirthParent u) ∧
        offShortAtlasPaintArm C W=P.left ∧ offShortAtlasPaintArm C V=P.right ∧
        x∈offExposeEndpoints s ∧ x∈offExposeEndpoints s' ∧
        (∀ q∈W,x∈offExposeEndpoints q.2) ∧
        (∀ q∈V,x∈offExposeEndpoints q.2) ∧
        ∃ (σ : Offer) (_hσ : σ∈C.roster),
          C.physical σ=P.terminal ∧ degreeGateBirthChild σ s ∧ degreeGateBirthChild σ s' ∧
          ∀ v∈({σ.a,σ.b,σ.c}:Finset ℕ),v∈U := by
  intro T
  have hRaw :
      ∃ hZ : z∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G,
        ((offNativeSelectedMarkedSector N d (k+1+a) (k+1+b) (k+1) (2*L+1) G base
          ⟨z,hZ⟩=.returnOld) ∨
         (offNativeSelectedMarkedSector N d (k+1+a) (k+1+b) (k+1) (2*L+1) G base
          ⟨z,hZ⟩=.returnShort)) ∧
        decide ((z.2.1.1[k]?).map Prod.snd=(z.2.1.2[k]?).map Prod.snd)=shared := by
    rcases hz with h|h
    · obtain ⟨hZ,_,_,_,_,hOld,hBit⟩ :=
        off_short_old_actual_selected_mem N d k a b L B G base shared z h
      exact ⟨hZ,Or.inl hOld,hBit⟩
    · obtain ⟨v,hv,he⟩ := Finset.mem_map.mp h
      change v.val=z at he
      subst z
      have hv' := (Finset.mem_filter.mp hv).2
      exact ⟨v.property,Or.inr hv'.2.2.2.2.1,hv'.2.2.2.2.2⟩
  obtain ⟨hZ,hSector,hOrientation⟩ := hRaw
  let J := offNativeSelectedMarkLift N d (k+1+a) (k+1+b) (k+1) G base z hZ
  let C₀ := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
  let hs₀ := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
  let U := offShortFormalPairSupport C₀ hs₀ J.t J.u J.ht J.hu
  have hPositive :
      (offExposeEndpoints (degreeGateBirthParent J.t)).image C₀.φ=
        (offExposeEndpoints (degreeGateBirthParent J.u)).image C₀.φ ∧
      U.card-(U.image C₀.φ).card=1 := by
    rcases hSector with hOld|hFresh
    · have h := off_short_old_original_selector_fields N d (k+1+a) (k+1+b) (k+1) (2*L+1)
        G base ⟨z,hZ⟩ hOld
      exact ⟨h.2.2.1,h.2.2.2.1⟩
    · unfold offNativeSelectedMarkedSector OffNativeOrderedMarkLift.sector
        offOriginalMarkedSector offNativeExposureSector at hFresh
      dsimp only at hFresh
      have h := (off_first_return_short_iff _ _ _ _ _ _ _).mp hFresh
      exact ⟨of_decide_eq_true h.2.2.1,h.2.2.2.1⟩
  obtain ⟨hEqual,hDefect⟩ := hPositive
  obtain ⟨P,Q,hLen,hLeft,hRight,hFull,hFullPaint,_,_,hAllowed,t,u,ht,hu,hLocal,hPaint,hT,hU,hCut⟩ :=
    off_short_original_native_marked_full_local_atlas N d (k+1+a) (k+1+b) k G base z hZ hSort
  let j := d-P.earlier.length
  let f := degreeGateWordEnd z.1 P.earlier
  let C := degreeGateLayers T (degreeGateCoverStart f.1 f.2 base) j
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start f.1 f.2 base) j
  let e₁ := degreeGateBirthParent t
  let e₂ := degreeGateBirthParent u
  have hL₀ : degreeGateResourceAddress C₀ hs₀ (degreeGateBirthParent J.t) (C₀.live J.t J.ht).1 =
      P.earlier++(P.terminal,P.leftStart)::P.left := by
    have h := (congrArg Prod.fst J.addrLeft).trans hLeft.symm
    rw [OffShortRawParts.leftWord,List.append_assoc] at h
    exact h
  have hR₀ : degreeGateResourceAddress C₀ hs₀ (degreeGateBirthParent J.u) (C₀.live J.u J.hu).1 =
      P.earlier++(P.terminal,P.rightStart)::P.right := by
    have h := (congrArg Prod.fst J.addrRight).trans hRight.symm
    rw [OffShortRawParts.rightWord,List.append_assoc] at h
    exact h
  have hL : degreeGateResourceAddress C hs e₁ (C.live t ht).1=(P.terminal,P.leftStart)::P.left :=
    congrArg Prod.fst hT
  have hR : degreeGateResourceAddress C hs e₂ (C.live u hu).1=(P.terminal,P.rightStart)::P.right :=
    congrArg Prod.fst hU
  have hEq := off_short_old_reroot_equal_exposures C₀ C hs₀ hs
    (degreeGateBirthParent J.t) (degreeGateBirthParent J.u) e₁ e₂
    (C₀.live J.t J.ht).1 (C₀.live J.u J.hu).1 (C.live t ht).1 (C.live u hu).1
    P.earlier P.left P.right P.terminal P.leftStart P.rightStart hL₀ hR₀ hL hR hEqual
  have hDistinct : degreeGateResourceAddress C hs e₁ (C.live t ht).1≠
      degreeGateResourceAddress C hs e₂ (C.live u hu).1 := by
    intro he
    rw [hL,hR] at he
    have hRaw : z.2.1.1=z.2.1.2 := by
      rw [←hLeft,←hRight]
      simpa [OffShortRawParts.leftWord,OffShortRawParts.rightWord,List.append_assoc]
        using congrArg (List.append P.earlier) he
    obtain ⟨_,_,hX⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨⟨m,n⟩,hMN,hObj⟩ := Finset.mem_image.mp hX
    obtain ⟨_,hNe,hType,_,_,_⟩ := Finset.mem_filter.mp hMN
    apply hNe
    exact Prod.ext ((congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hObj).trans
      (hRaw.trans (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hObj).symm)) hType
  have hDef : Q.full.card-(Q.full.image Q.fullPaint).card=1 := by
    rw [hFull,hFullPaint]
    exact hDefect
  obtain ⟨hNe,hShared,hLocalDef,_⟩ :=
    off_short_old_reroot_actual_defect_anchor Q C hs t u ht hu hLocal hPaint hDef hDistinct hEq
  obtain ⟨x,hX₁,hX₂,hx,hy,hy',hyy',hPaintEq,hPaintNe⟩ :=
    off_short_old_ordered_formal_terminals C hs t u ht hu hNe hShared hEq
  have hx₁ : x∈offExposeEndpoints e₁ := by rw [hX₁]; simp
  have hx₂ : x∈offExposeEndpoints e₂ := by rw [hX₂]; simp
  obtain ⟨s,s',W,V,hW,hV,hPW,hPV,hxs,hxs',hAW,hAV⟩ :=
    off_short_actual_local_shared_anchor C hs (degree_gate_unique_top_layers T _ _ base j)
      e₁ e₂ (C.live t ht).1 (C.live u hu).1 P.terminal P.leftStart P.rightStart
      P.left P.right x hL hR hCut hx₁ hx₂
  obtain ⟨σ,hσ,hσS,hσT,hσPhys,_,_,hSupport⟩ :=
    off_short_old_actual_two_starts_one_birth C hs s s' e₁ e₂
      (C.live t ht).1 (C.live u hu).1 W V hW hV P.terminal P.leftStart P.rightStart
      (by rw [hPW]; exact hL) (by rw [hPV]; exact hR)
  have hFlag := off_short_old_actual_raw_exit_bit P k hLen
  rw [hLeft,hRight,hOrientation] at hFlag
  rw [hLocal,hPaint] at hLocalDef
  exact ⟨P,hLen,hLeft,hRight,hAllowed,hFlag.symm,t,u,ht,hu,x,s,s',W,V,
    hT,hU,hCut,hLocalDef,hx,hy,hy',hyy',hPaintEq,hPaintNe,hW,hV,hPW,hPV,hxs,hxs',hAW,hAV,
    σ,hσ,hσPhys,hσS,hσT,hSupport⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

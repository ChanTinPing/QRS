module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldPackedDispatch
public import TrueFourCycleIndependentOffShortSoleAliasSigmaPivotTag
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The actual old roster, including the literal kth exit bit,
satisfies the packed-rim Nodup gate before any seed budget. -/
theorem off_short_old_actual_selected_packed_nodup
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hG : G.Sublist (physicalCompleteGraph N))
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortActualOldSelected N d k a b L B G base shared) :
    let T := liveProposals (physicalCompleteOffers N) G
    ∃ (P : OffShortRawParts) (x s t y : ℕ) (A B' : List ℕ),
      P.earlier.length=k ∧ P.leftWord=z.2.1.1 ∧ P.rightWord=z.2.1.2 ∧
      OffShortAliasRimTrace x s A P.left ∧ OffShortAliasRimTrace x t B' P.right ∧
      (s::A).getLast?=some y ∧ (t::B').getLast?=some y ∧
      x∉s::A ∧ x∉t::B' ∧
      A.length=a ∧ B'.length=b ∧ degreeGateAllowedWord T z.1 none P.earlier ∧
      (∃ τ₃ : ℕ,faceVerts z.2.2={x,y,τ₃} ∧
        τ₃∈offNativePairFootprint z.1 z.2.1.1 z.2.1.2) ∧
      (if s=t then (offShortAliasJoinedRim (s::A) (t::B')).dropLast.Nodup
       else (offShortAliasJoinedRim (s::A) (t::B')).Nodup) ∧
      let u := 1+a+b
      ∃ (f : CutEdge G) (hf : f.val∈faceEdges P.terminal),
      f.val=degreeGateWordEnd z.1 P.earlier ∧
      ∃ (j : Fin 3),j=offShortAliasSigmaPivotCode P.terminal f.val hf ∧
      P.leftStart=edge x s ∧ P.rightStart=edge x t ∧
      ∃ q∈offShortAliasFixedLiveWheelBank N u shared,
        offShortAliasFixedSeed N u shared q⊆G.toFinset ∧
        (if shared then ∃ w, List.ofFn (fun i=>(q i).val)=
          x::w::(offShortAliasJoinedRim (s::A) (t::B')).dropLast ∧
          faceEdges P.terminal={edge x s,edge x w,edge s w}
         else List.ofFn (fun i=>(q i).val)=x::offShortAliasJoinedRim (s::A) (t::B') ∧
          faceEdges P.terminal={edge x s,edge x t,edge s t}) := by
  intro T
  obtain ⟨P,hLen,hPL,hPR,hPrefix,hFlag,u,v,hu,hv,x,s,t,W,V,hL,hR,hCut,hDef,hX,hB,hC,hBC,hMeet,hPaintX,
    hW,hV,hPW,hPV,hxs,hxt,hAW,hAV,σ,hσ,hPhys,hS,hT,hCorner⟩ :=
    off_short_old_selected_actual_local_arms N d k a b L B G base shared hSort z hz
  let f := degreeGateWordEnd z.1 P.earlier
  let j := d-P.earlier.length
  let C := degreeGateLayers T (degreeGateCoverStart f.1 f.2 base) j
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start f.1 f.2 base) j
  let e₁ := degreeGateBirthParent u
  let e₂ := degreeGateBirthParent v
  let U := offShortFormalPairSupport C hs u v hu hv
  have he₁ : e₁∈C.graph := (C.live u hu).1
  have he₂ : e₂∈C.graph := (C.live v hv).1
  have hs₁ := off_short_old_atlas_arm_start_mem C s e₁ W hW he₁
  have hs₂ := off_short_old_atlas_arm_start_mem C t e₂ V hV he₂
  have hAdr₁ : degreeGateResourceAddress C hs e₁ he₁=(P.terminal,P.leftStart)::P.left :=
    congrArg Prod.fst hL
  have hAdr₂ : degreeGateResourceAddress C hs e₂ he₂=(P.terminal,P.rightStart)::P.right :=
    congrArg Prod.fst hR
  have hFirst₁ := off_short_old_atlas_arm_first_address C hs s e₁ W hW he₁ P.terminal P.leftStart
    (by rw [hPW]; exact hAdr₁)
  have hDis := off_short_actual_alias_postbirth_top_disjoint C hs
    (degree_gate_unique_top_layers T _ _ base j) s t e₁ e₂ hs₁ hs₂ he₁ he₂ W V hW hV
    (by rw [hFirst₁]; rfl) (by rw [hAdr₁,hAdr₂]; exact hCut)
  have hStartL : offShortFormalOther x s∈U := by
    apply hCorner
    rcases hS with rfl|rfl <;> unfold offShortFormalOther <;> split <;> simp
  have hStartR : offShortFormalOther x t∈U := by
    apply hCorner
    rcases hT with rfl|rfl <;> unfold offShortFormalOther <;> split <;> simp
  have hUL := off_short_old_actual_rim_top_mem_support C hs s e₁ e₂ W hW hs₁ he₁ he₂
  have hUR₀ := off_short_old_actual_rim_top_mem_support C hs t e₂ e₁ V hV hs₂ he₂ he₁
  have hUR : ∀ z∈V.map (fun q=>q.1.c),z∈U := by
    intro q hq
    simpa only [U,offShortFormalPairSupport,Finset.union_comm] using hUR₀ q hq
  have hInit (h : s≠t) : offShortFormalOther x s≠offShortFormalOther x t :=
    fun h' => (off_short_old_actual_sigma_distinct_roles C σ hσ s t hS hT h x hxs hxt).2.1
      (congrArg C.φ h')
  have hPack := off_short_old_oriented_actual_rims_packed U C σ s t e₁ e₂ hS hT W V hW hV
    x hxs hxt hAW hAV hDis hInit hStartL hStartR hUL hUR hB hC hBC hMeet hDef
  let A := (W.map (fun q=>q.1.c)).map C.φ
  let B' := (V.map (fun q=>q.1.c)).map C.φ
  let p := C.φ (offShortFormalOther x s)
  let q := C.φ (offShortFormalOther x t)
  let y := C.φ (offShortFormalOther x e₁)
  have hTrace₁ := off_short_actual_atlas_arm_rim_readout C s e₁ W hW x hxs hAW
  have hTrace₂ := off_short_actual_atlas_arm_rim_readout C t e₂ V hV x hxt hAV
  have hList₁ := off_short_old_atlas_rim_is_top_list C s e₁ W hW x hxs hAW
  have hList₂ := off_short_old_atlas_rim_is_top_list C t e₂ V hV x hxt hAV
  have hLast₁ := off_short_old_actual_atlas_last_painted C s e₁ W hW x hxs hAW
  have hLast₂ := off_short_old_actual_atlas_last_painted C t e₂ V hV x hxt hAV
  have hLastW := off_short_old_actual_atlas_last_other C s e₁ W hW x hxs hAW
  have hLastV := off_short_old_actual_atlas_last_other C t e₂ V hV x hxt hAV
  have hxσ : x∈({σ.a,σ.b,σ.c}:Finset ℕ) := by
    rcases hS with h|h
    · have hx : x ∈ ({σ.a,σ.c} : Finset ℕ) := by rw [h] at hxs; exact hxs
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
      exact hx.elim Or.inl (fun h => Or.inr (Or.inr h))
    · have hx : x ∈ ({σ.b,σ.c} : Finset ℕ) := by rw [h] at hxs; exact hxs
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
      exact Or.inr hx
  have hNeOwn (s₀ : Edge) (hh : degreeGateBirthChild σ s₀) (hx : x∈offExposeEndpoints s₀) :
      x≠offShortFormalOther x s₀ := by
    rcases hh with rfl|rfl <;>
      simp only [offExposeEndpoints,Finset.mem_insert,Finset.mem_singleton] at hx <;>
      rcases hx with rfl|rfl <;>
      simp [offShortFormalOther,(σ.ab.trans σ.bc).ne,(σ.ab.trans σ.bc).ne.symm,σ.bc.ne,σ.bc.ne.symm]
  have hxc : x≠offShortFormalOther x e₂ := by
    intro he
    exact hPaintX ((congrArg C.φ he).trans hMeet.symm)
  have hNo (s₀ f₀ : Edge) (D : List (Offer×Edge)) (hd : OffShortAtlasArm C s₀ D f₀)
      (hChild : degreeGateBirthChild σ s₀) (hx₀ : x∈offExposeEndpoints s₀)
      (hs₀ : offShortFormalOther x s₀∈U) (hU : ∀ j∈D.map (fun z=>z.1.c),j∈U) :
        C.φ x∉((offShortFormalOther x s₀)::D.map (fun z=>z.1.c)).map C.φ := by
    intro hh
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hh
    have hvU : v∈U := by
      rcases List.mem_cons.mp hv with rfl|hv
      · exact hs₀
      · exact hU v hv
    have hvc : v≠offShortFormalOther x e₂ := by
      intro h
      exact hPaintX (he.symm.trans ((congrArg C.φ h).trans hMeet.symm))
    have hi := off_short_single_defect_erase_inj U C.φ (offShortFormalOther x e₁)
      (offShortFormalOther x e₂) hB hC hBC hMeet hDef
    have hvx := hi (Finset.mem_erase.mpr ⟨hvc,hvU⟩) (Finset.mem_erase.mpr ⟨hxc,hX⟩) he
    rcases List.mem_cons.mp hv with h|h
    · exact (hNeOwn s₀ hChild hx₀) (hvx.symm.trans h)
    · exact (off_short_old_sigma_corner_not_top C s₀ f₀ D hd σ hChild x hxσ) (hvx ▸ h)
  have hTr₁ : OffShortAliasRimTrace (C.φ x) p A P.left := by
    dsimp only at hTrace₁
    rw [hPW] at hTrace₁
    have hLabels : (W.map (fun z => offShortFormalOther x z.2)).map C.φ = A :=
      congrArg (List.map C.φ) hList₁
    rw [←hLabels]
    simpa only [p,List.map_map,Function.comp_def] using hTrace₁
  have hTr₂ : OffShortAliasRimTrace (C.φ x) q B' P.right := by
    dsimp only at hTrace₂
    rw [hPV] at hTrace₂
    have hLabels : (V.map (fun z => offShortFormalOther x z.2)).map C.φ = B' :=
      congrArg (List.map C.φ) hList₂
    rw [←hLabels]
    simpa only [q,List.map_map,Function.comp_def] using hTrace₂
  have hY₂ : (q::B').getLast?=some y := by
    change _=some (C.φ (offShortFormalOther x e₁))
    rw [hMeet]
    exact hLast₂
  have hXA : C.φ x∉p::A := hNo s e₁ W hW hS hxs hStartL hUL
  have hXB : C.φ x∉q::B' := hNo t e₂ V hV hT hxt hStartR hUR
  have hPacked : if p=q then (offShortAliasJoinedRim (p::A) (q::B')).dropLast.Nodup
      else (offShortAliasJoinedRim (p::A) (q::B')).Nodup := by
    by_cases he : s=t
    · have hpq : p=q := by unfold p q; rw [he]
      rw [if_pos hpq]
      simpa only [if_pos he,List.map_cons] using hPack
    · have hpq : p≠q :=
        (off_short_old_actual_sigma_distinct_roles C σ hσ s t hS hT he x hxs hxt).2.1
      rw [if_neg hpq]
      simpa only [if_neg he,List.map_cons] using hPack
  obtain ⟨hNative,_,_,_,_,hOldSector,_⟩ :=
    off_short_old_actual_selected_mem N d k a b L B G base shared z hz
  have hLengths : z.2.1.1.length=k+1+a ∧ z.2.1.2.length=k+1+b := by
    obtain ⟨_,_,hX⟩ := Finset.mem_biUnion.mp hNative
    obtain ⟨⟨m,n⟩,hmn,hE⟩ := Finset.mem_image.mp hX
    obtain ⟨_,_,_,hA,hB,_⟩ := Finset.mem_filter.mp hmn
    exact ⟨(congrArg (fun w : DegreeGateHostMarkedObject=>w.2.1.1) hE) ▸ hA,
      (congrArg (fun w : DegreeGateHostMarkedObject=>w.2.1.2) hE) ▸ hB⟩
  have hAL : A.length=a := by
    have hOld := (congrArg List.length hPL).trans hLengths.1
    have hTrace := off_short_alias_rim_trace_length (C.φ x) p A P.left hTr₁
    simp [OffShortRawParts.leftWord,hLen] at hOld
    omega
  have hBL : B'.length=b := by
    have hOld := (congrArg List.length hPR).trans hLengths.2
    have hTrace := off_short_alias_rim_trace_length (C.φ x) q B' P.right hTr₂
    simp [OffShortRawParts.rightWord,hLen] at hOld
    omega
  have hTip : ∃ τ₃ : ℕ,faceVerts z.2.2={C.φ x,y,τ₃} ∧
      τ₃∈offNativePairFootprint z.1 z.2.1.1 z.2.1.2 := by
    let J := offNativeSelectedMarkLift N d (k+1+a) (k+1+b) (k+1) G base z hNative
    let C₀ := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
    let hs₀ := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
    have hTyped₀ : degreeGateTyped C₀ T :=
      degree_gate_layers_typed (degreeGateCoverStart z.1.1 z.1.2 base) T
        (by simp [degreeGateTyped,degreeGateCoverStart]) d
    have hRoot : degreeGatePaintEdge C₀.φ (0,1)=z.1 := by
      have hRootG := (off_short_old_actual_selected_card_guard N d k a b L B G base shared z hz).2.2
      have hSort' : z.1.1≤z.1.2 := hSort ⟨z.1,hRootG⟩
      have h0 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
      have h1 := (degree_gate_layers_extends (degreeGateCoverStart z.1.1 z.1.2 base) T (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
      unfold degreeGatePaintEdge
      rw [h0,h1]
      exact Prod.ext (min_eq_left hSort') (max_eq_right hSort')
    have hEnd₀ := degree_gate_address_current C₀ hs₀ (degreeGateBirthParent J.t) (C₀.live J.t J.ht).1
    have hEnd := degree_gate_address_current C hs e₁ he₁
    change degreeGateWordEnd (degreeGatePaintEdge C₀.φ (0,1))
      (degreeGateOfferAddress C₀ hs₀ J.t J.ht).1 =
        degreeGatePaintEdge C₀.φ (degreeGateBirthParent J.t) at hEnd₀
    rw [congrArg Prod.fst J.addrLeft,hRoot,←hPL] at hEnd₀
    rw [hAdr₁] at hEnd
    have hPhysEnd : degreeGatePaintEdge C₀.φ (degreeGateBirthParent J.t)=degreeGatePaintEdge C.φ e₁ := by
      rw [←hEnd₀,←hEnd]
      simpa [OffShortRawParts.leftWord,List.append_assoc] using
        off_short_old_exposure_reroot_address z.1 (degreeGatePaintEdge C.φ (0,1))
          P.earlier P.terminal P.leftStart P.left
    have hMark : C.physical u=z.2.2 := congrArg Prod.snd hL
    have hThird : J.third=C.φ u.c := by
      change degreeGateThird (degreeGatePaintEdge C₀.φ (degreeGateBirthParent J.t)) z.2.2=_
      rw [hPhysEnd,←hMark]
      exact degree_gate_painted_birth_third C u hu
    obtain ⟨_,_,_,_,hOld⟩ :=
      off_short_old_original_selector_fields N d (k+1+a) (k+1+b) (k+1) (2*L+1)
        G base ⟨z,hNative⟩ hOldSector
    have hSupport := off_short_native_pair_painted_footprint C₀ hs₀ T hTyped₀ J.t J.u J.ht J.hu
    dsimp only at hSupport
    have hWordL : degreeGateResourceAddress C₀ hs₀ (degreeGateBirthParent J.t)
        (C₀.live J.t J.ht).1 = z.2.1.1 := congrArg Prod.fst J.addrLeft
    have hWordR : degreeGateResourceAddress C₀ hs₀ (degreeGateBirthParent J.u)
        (C₀.live J.u J.hu).1 = z.2.1.2 := congrArg Prod.fst J.addrRight
    rw [hWordL,hWordR,hRoot] at hSupport
    refine ⟨C.φ u.c,?_,?_⟩
    · have hx₀ : x∈offExposeEndpoints e₁ := by
        cases hW with
        | empty => exact hxs
        | step hr hc hTail =>
          have aux : ∀ (r e : Edge) (D : List (Offer×Edge)), OffShortAtlasArm C r D e →
              x∈offExposeEndpoints r → (∀ q∈D,x∈offExposeEndpoints q.2) → x∈offExposeEndpoints e := by
            intro r e D hD
            induction hD with
            | empty => intro h _; exact h
            | step _ _ _ ih =>
              intro _ h
              exact ih (h _ List.mem_cons_self) (fun q hq=>h q (List.mem_cons_of_mem _ hq))
          exact aux _ _ _ (OffShortAtlasArm.step hr hc hTail) hxs hAW
      have hFaceU : faceVerts (C.physical u)={C.φ u.a,C.φ u.b,C.φ u.c} := by
        have hFace := off_short_old_painted_sigma_edges C u hu
        have hAB : edge (C.φ u.a) (C.φ u.b)∈faceEdges (C.physical u) := by rw [hFace]; simp
        have hBC : edge (C.φ u.b) (C.φ u.c)∈faceEdges (C.physical u) := by rw [hFace]; simp
        have hAC : edge (C.φ u.a) (C.φ u.c)∈faceEdges (C.physical u) := by rw [hFace]; simp
        obtain ⟨ha,hb,hab⟩ := edge_mem_faceEdges_iff.mp hAB
        obtain ⟨_,hc,hbc⟩ := edge_mem_faceEdges_iff.mp hBC
        have hac := (edge_mem_faceEdges_iff.mp hAC).2.2
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro w hw
          simp only [Finset.mem_insert,Finset.mem_singleton] at hw
          rcases hw with rfl|rfl|rfl <;> assumption
        · simp [faceVerts_card,hab,hac,hbc]
      rw [←hMark,hFaceU]
      simp only [e₁,offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,
        Finset.mem_insert,Finset.mem_singleton] at hx₀
      rcases hx₀ with rfl|rfl
      · simp [y,e₁,offShortFormalOther,degreeGateBirthParent]
      · simp [y,e₁,offShortFormalOther,degreeGateBirthParent,u.ab.ne.symm,Finset.pair_comm,
          Finset.insert_comm]
        ext z
        simp only [Finset.mem_insert,Finset.mem_singleton,or_left_comm,or_comm,or_assoc]
    · rw [←hThird,←hSupport]
      exact hOld
  refine ⟨P,C.φ x,p,q,y,A,B',hLen,hPL,hPR,hTr₁,hTr₂,hLast₁,hY₂,hXA,hXB,
    hAL,hBL,hPrefix,hTip,hPacked,?_⟩
  intro wheelLength
  have hTyped : degreeGateTyped C T :=
    degree_gate_layers_typed (degreeGateCoverStart f.1 f.2 base) T
      (by simp [degreeGateTyped,degreeGateCoverStart]) j
  have hLiveσ : P.terminal∈T := hPhys ▸ hTyped σ hσ
  have hLiveA : ∀ w∈P.left,w.1∈T := by
    rw [←hPW]
    exact off_short_actual_atlas_arm_painted_types C N G hTyped s e₁ W hW
  have hLiveB : ∀ w∈P.right,w.1∈T := by
    rw [←hPV]
    exact off_short_actual_atlas_arm_painted_types C N G hTyped t e₂ V hV
  have hAdmitA := ((degree_gate_physical_ball_offers f.1 f.2 base T j _ _).mp
    ⟨u,hu,hL⟩).1
  have hAdmitB := ((degree_gate_physical_ball_offers f.1 f.2 base T j _ _).mp
    ⟨v,hv,hR⟩).1
  have hFirst₂ := off_short_old_atlas_arm_first_address C hs t e₂ V hV he₂ P.terminal P.rightStart
    (by rw [hPV]; exact hAdr₂)
  have hExitS := degree_gate_address_current C hs s hs₁
  have hExitT := degree_gate_address_current C hs t hs₂
  rw [hFirst₁] at hExitS
  rw [hFirst₂] at hExitT
  have hExitL : P.leftStart=degreeGatePaintEdge C.φ s := by
    simpa [degreeGateWordEnd] using hExitS
  have hExitR : P.rightStart=degreeGatePaintEdge C.φ t := by
    simpa [degreeGateWordEnd] using hExitT
  have hXP : C.φ x∉offShortAliasJoinedRim (p::A) (q::B') := by
    intro hw
    unfold offShortAliasJoinedRim at hw
    rcases List.mem_append.mp hw with hw|hw
    · exact hXA hw
    · exact hXB (List.mem_reverse.mp (List.mem_of_mem_drop hw))
  have hSS : degreeGatePaintEdge C.φ s=edge (C.φ x) p := by
    rcases hS with rfl|rfl <;>
      simp only [offExposeEndpoints,Finset.mem_insert,Finset.mem_singleton] at hxs <;>
      rcases hxs with rfl|rfl <;>
      simp [p,offShortFormalOther,degreeGatePaintEdge,canonicalEdge,edge,
        min_comm,max_comm,(σ.ab.trans σ.bc).ne.symm,σ.bc.ne.symm]
  have hTT : degreeGatePaintEdge C.φ t=edge (C.φ x) q := by
    rcases hT with rfl|rfl <;>
      simp only [offExposeEndpoints,Finset.mem_insert,Finset.mem_singleton] at hxt <;>
      rcases hxt with rfl|rfl <;>
      simp [q,offShortFormalOther,degreeGatePaintEdge,canonicalEdge,edge,
        min_comm,max_comm,(σ.ab.trans σ.bc).ne.symm,σ.bc.ne.symm]
  have hRoot := (off_short_old_actual_selected_card_guard N d k a b L B G base shared z hz).2.2
  let e : CutEdge G := ⟨z.1,hRoot⟩
  obtain ⟨_,v₁,_,_,hv₁⟩ := off_native_actual_forward_decorate G T
    (fun _ ht=>(Finset.mem_filter.mp ht).2) P.earlier e none hPrefix
  have hv₁' : v₁.val = f := hv₁
  have hfSorted : f.1≤f.2 := by rw [←hv₁']; exact hSort v₁
  have hCanon : canonicalEdge f.1 f.2=f :=
    Prod.ext (min_eq_left hfSorted) (max_eq_right hfSorted)
  have hfType : v₁.val∈faceEdges P.terminal := by
    have hIncoming := hAdmitA.2.2.1
    rw [hCanon,←hv₁'] at hIncoming
    exact mem_faceEdges.mpr hIncoming
  refine ⟨v₁,hfType,hv₁,offShortAliasSigmaPivotCode P.terminal v₁.val hfType,rfl,
    hExitL.trans hSS,hExitR.trans hTT,?_⟩
  by_cases he : s=t
  · have hpq : p=q := by unfold p q; rw [he]
    have hRaw : P.leftStart=P.rightStart := by rw [hExitL,hExitR,he]
    rw [hRaw] at hFlag
    have hShared : shared=true := (by simpa using hFlag.symm)
    have hOne : P.left≠P.right := by
      intro hw
      have hFull : z.2.1.1=z.2.1.2 := by
        rw [←hPL,←hPR]
        simp [OffShortRawParts.leftWord,OffShortRawParts.rightWord,hRaw,hw]
      obtain ⟨hZ,_,_,_,_,_,_⟩ := off_short_old_actual_selected_mem N d k a b L B G base shared z hz
      obtain ⟨_,_,hX⟩ := Finset.mem_biUnion.mp hZ
      obtain ⟨⟨m,n⟩,hN,hE⟩ := Finset.mem_image.mp hX
      obtain ⟨_,hn,hty,_,_,_⟩ := Finset.mem_filter.mp hN
      exact hn (Prod.ext ((congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hE).trans
        (hFull.trans (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hE).symm)) hty)
    rw [hRaw] at hAdmitA hCut
    rw [←hpq] at hTr₂ hY₂ hXB hXP
    have hNoCut : ¬DegreeGateSharedIndex ((P.terminal,P.rightStart)::P.left)
      ((P.terminal,P.rightStart)::P.right) 1 := fun h=>(by have := (hCut 1).mp h; omega)
    have hLong := off_short_old_actual_shared_length T (canonicalEdge f.1 f.2) P.rightStart
      P.terminal (C.φ x) p y A B' P.left P.right hTr₁ hTr₂ hLast₁ hY₂ hAdmitA hAdmitB hOne hNoCut
    obtain ⟨v₀,hv₀,hvx,hvp,hFace⟩ := off_short_old_actual_sigma_shared_roles C σ hσ s hS x hxs
    have hOldV : v₀∈U := hCorner v₀ hv₀
    have hvL : v₀∉offShortFormalOther x s::W.map (fun z=>z.1.c) := by
      simpa [hvp] using off_short_old_sigma_corner_not_top C s e₁ W hW σ hS v₀ hv₀
    have hvR : v₀∉offShortFormalOther x t::V.map (fun z=>z.1.c) := by
      have hvq : v₀ ≠ offShortFormalOther x t := by rw [←he]; exact hvp
      simpa [hvq] using off_short_old_sigma_corner_not_top C t e₂ V hV σ hT v₀ hv₀
    have hvb : v₀≠offShortFormalOther x e₁ := by
      intro h
      have hm := List.mem_of_getLast? hLastW
      exact hvL (h.symm ▸ hm)
    have hvc : v₀≠offShortFormalOther x e₂ := by
      intro h
      have hm := List.mem_of_getLast? hLastV
      exact hvR (h.symm ▸ hm)
    have hvNo (R₀ : List ℕ) (hU : ∀ j∈R₀,j∈U) (hNo : v₀∉R₀) : C.φ v₀∉R₀.map C.φ := by
      intro hh
      obtain ⟨j,hj,hjV⟩ := List.mem_map.mp hh
      have hi := off_short_single_defect_erase_inj U C.φ (offShortFormalOther x e₁)
        (offShortFormalOther x e₂) hB hC hBC hMeet hDef
      by_cases hc : j=offShortFormalOther x e₂
      · exact hvb ((hi (Finset.mem_erase.mpr ⟨hBC,hB⟩) (Finset.mem_erase.mpr ⟨hvc,hOldV⟩)
          (hMeet.trans (by simpa [hc] using hjV))).symm)
      · exact hNo ((hi (Finset.mem_erase.mpr ⟨hc,hU j hj⟩)
          (Finset.mem_erase.mpr ⟨hvc,hOldV⟩) hjV) ▸ hj)
    have hz₁ : C.φ v₀∉p::A := hvNo _ (fun j hj=>by
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hStartL
      · exact hUL j hj) hvL
    have hz₂ : C.φ v₀∉p::B' := by
      rw [hpq]
      exact hvNo _ (fun j hj=>by
        rcases List.mem_cons.mp hj with rfl|hj
        · exact hStartR
        · exact hUR j hj) hvR
    have hzJ : C.φ v₀∉(offShortAliasJoinedRim (p::A) (p::B')).dropLast := by
      intro h
      have hJ := List.mem_of_mem_dropLast h
      unfold offShortAliasJoinedRim at hJ
      rcases List.mem_append.mp hJ with hJ|hJ
      · exact hz₁ hJ
      · exact hz₂ (List.mem_reverse.mp (List.mem_of_mem_drop hJ))
    have hZX : C.φ v₀≠C.φ x := by
      have hi := off_short_single_defect_erase_inj U C.φ (offShortFormalOther x e₁)
        (offShortFormalOther x e₂) hB hC hBC hMeet hDef
      intro h
      exact hvx (hi (Finset.mem_erase.mpr ⟨hvc,hOldV⟩) (Finset.mem_erase.mpr ⟨hxc,hX⟩) h)
    have hND : (offShortAliasJoinedRim (p::A) (p::B')).dropLast.Nodup := by
      simpa only [←hpq,if_pos rfl] using hPacked
    have hFace' : faceEdges P.terminal={edge (C.φ x) p,edge (C.φ x) (C.φ v₀),edge p (C.φ v₀)} :=
      hPhys ▸ hFace
    obtain ⟨w,hw,hEq,hLive⟩ := off_short_old_shared_literal_join_live_code N G P.terminal
      (C.φ x) p (C.φ v₀) y P.left P.right A B' hG hLiveσ hFace' hTr₁ hTr₂ hLiveA hLiveB hLast₁
      hY₂ hXA hXB hLong hND (fun h=>hXP (List.mem_of_mem_dropLast h)) hzJ hZX
    dsimp only [wheelLength]
    rw [←hAL,←hBL,hShared,←hpq]
    exact ⟨w,hw,hLive,C.φ v₀,hEq,hFace'⟩
  · obtain ⟨_,hpq,hFace⟩ := off_short_old_actual_sigma_distinct_roles C σ hσ s t hS hT he x hxs hxt
    have hRaw : P.leftStart≠P.rightStart := by
      rw [hExitL,hExitR,hSS,hTT]
      intro h
      rcases edge_eq_iff.mp h with h|h
      · exact hpq h.2
      · exact hpq (h.2.trans h.1)
    have hShared : shared=false := by simpa [hRaw] using hFlag.symm
    change p ≠ q at hpq
    have hFace' : faceEdges P.terminal={edge (C.φ x) p,edge (C.φ x) q,edge p q} :=
      hPhys ▸ hFace
    have hVertices : faceVerts P.terminal={C.φ x,p,q} := by
      have h₁ := (edge_mem_faceEdges_iff.mp (show edge (C.φ x) p∈faceEdges P.terminal from
        hFace'.symm ▸ (by simp))).1
      have h₂ := (edge_mem_faceEdges_iff.mp (show edge (C.φ x) p∈faceEdges P.terminal from
        hFace'.symm ▸ (by simp))).2.1
      have h₃ := (edge_mem_faceEdges_iff.mp (show edge (C.φ x) q∈faceEdges P.terminal from
        hFace'.symm ▸ (by simp))).2.1
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with rfl|rfl|rfl <;> assumption
      · rw [faceVerts_card]
        have hpX : C.φ x≠p := fun h=>hXA (by simp [h])
        have hqX : C.φ x≠q := fun h=>hXB (by simp [h])
        have hNotX : C.φ x ∉ ({p,q}:Finset ℕ) := by simp [hpX,hqX]
        have hNotP : p ∉ ({q}:Finset ℕ) := by simpa using hpq
        rw [Finset.card_insert_of_not_mem hNotX,Finset.card_insert_of_not_mem hNotP,
          Finset.card_singleton]
    have hLong := off_short_old_actual_distinct_length T (canonicalEdge f.1 f.2) P.leftStart
      P.rightStart P.terminal (C.φ x) p q y A B' P.left P.right hpq hVertices
      hTr₁ hTr₂ hLast₁ hY₂ hAdmitA hAdmitB
    have hND : (offShortAliasJoinedRim (p::A) (q::B')).Nodup := by
      simpa only [if_neg hpq] using hPacked
    obtain ⟨w,hw,hEq,hLive⟩ := off_short_old_distinct_literal_join_live_code N G P.terminal
      (C.φ x) p q y P.left P.right A B' hG hLiveσ hFace' hTr₁ hTr₂ hLiveA hLiveB
      hLast₁ hY₂ hXA hXB hLong hND hXP
    dsimp only [wheelLength]
    rw [←hAL,←hBL,hShared]
    exact ⟨w,hw,hLive,hEq,hFace'⟩


end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

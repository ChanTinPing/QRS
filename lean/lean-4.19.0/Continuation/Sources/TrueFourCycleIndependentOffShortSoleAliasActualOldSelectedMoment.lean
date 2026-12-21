module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldSelectedReadback
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Original old selected roster, across *all* retained depths.
The common representative is chosen from the same q/pivot fibre;
no width factor counts the possible original roots or depths again. -/
theorem off_short_old_actual_selected_stopped_moment (L B a b : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      let J := offShortReleaseCutoff L N
      let u := 1+a+b
      let S := degreeGateNormHorizon h
      ∃ D : ℕ,∀ d≥D+J+1,∀ shared : Bool,∀ dial∈Icc (0:ℝ) 1,
        guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
          (fun G=>∑ k∈range J,
            ∑ z∈offShortActualOldSelected N d k a b L B G base shared,
              |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
          i 0 (physicalCompleteGraph N) ≤
          72*Real.exp 2*(offShortReleaseOldCap L N:ℝ)*degreeGateModelQ h 1*
            ((a+b).choose a:ℝ)*S^u*((N:ℝ)*h) := by
  filter_upwards [off_short_old_actual_decoded_native_stopped_moment L a b,
    off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hM hGrid hN
  intro i hi h J u S
  obtain ⟨D,hD⟩ := hM i hi
  refine ⟨D,?_⟩
  intro d hd shared dial hb
  let A (k : ℕ) (G : Graph) := offShortActualOldSelected N d k a b L B G base shared
  let depth (z : DegreeGateHostMarkedObject) := z.2.1.1.length-(1+a)
  have hDepth (G : Graph) (k : ℕ) (z : DegreeGateHostMarkedObject) (hz : z∈A k G) :
      depth z=k := by
    obtain ⟨hZ,_,_,_,_,_,_⟩ := off_short_old_actual_selected_mem N d k a b L B G base shared z hz
    obtain ⟨_,_,hX⟩ := Finset.mem_biUnion.mp hZ
    obtain ⟨⟨m,n⟩,hN,hE⟩ := Finset.mem_image.mp hX
    obtain ⟨_,_,_,hL,_,_⟩ := Finset.mem_filter.mp hN
    have hLength : z.2.1.1.length=k+1+a :=
      (congrArg (fun w : DegreeGateHostMarkedObject=>w.2.1.1) hE) ▸ hL
    unfold depth
    omega
  let ready (G : Graph) (z : DegreeGateHostMarkedObject) :=
    offShortReleaseGood N i G ∧ z∈A (depth z) G
  have hRead (G : Graph) (z : DegreeGateHostMarkedObject) (hz : ready G z) :=
    off_short_old_actual_selected_readback N d (depth z) a b L B G base shared
      (fun f=>(physicalCompleteGraph_labels N (hz.1.2.2.subset (List.mem_toFinset.mp f.property))).1.le)
      hz.1.2.2 z hz.2
  let wheel (G : Graph) (z : DegreeGateHostMarkedObject) : Fin (u+1)→Fin N :=
    if hz : ready G z then (Classical.choose (hRead G z hz)).q
    else fun _=>⟨0,by omega⟩
  let pivot (G : Graph) (z : DegreeGateHostMarkedObject) : Fin 3 :=
    if hz : ready G z then (Classical.choose (hRead G z hz)).pivot else 0
  have hOut (G : Graph) (hg : offShortReleaseGood N i G) (k : ℕ)
      (z : DegreeGateHostMarkedObject) (hz : z∈A k G) :
      ∃ (c : OffShortOldLocalReadback N a b G shared) (P : DegreeGateWord),
        c.q=wheel G z ∧ c.pivot=pivot G z ∧
        P.length=k ∧ degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) z.1 none P ∧
        degreeGateWordEnd z.1 P=c.f.val ∧ z.2.1.1=P++c.leftWord ∧ z.2.1.2=P++c.rightWord ∧
        ∃ w,faceVerts z.2.2={c.x,c.y,w} ∧ w∈offNativePairFootprint z.1 z.2.1.1 z.2.1.2 := by
    have hK := hDepth G k z hz
    have hReady : ready G z := ⟨hg,by rw [hK]; exact hz⟩
    let c := Classical.choose (hRead G z hReady)
    obtain ⟨P,hLength,hLegal,hEnd,hL,hR,hOld⟩ := Classical.choose_spec (hRead G z hReady)
    exact ⟨c,P,by simp [wheel,hReady,c],by simp [pivot,hReady,c],hLength.trans hK,hLegal,hEnd,hL,hR,hOld⟩
  apply hD d hd shared dial hb A wheel pivot
  · intro G hg k hk z hz
    obtain ⟨c,_,hQ,_,_,_,_,_,_,_⟩ := hOut G hg k z hz
    obtain ⟨hJ,hZ,_⟩ := off_short_old_actual_selected_card_guard N d k a b L B G base shared z hz
    exact ⟨hJ,hZ,hQ ▸ c.qBank,hQ ▸ c.qLive⟩
  · intro G hg q j
    let Fibre (k : ℕ) := ((A k G).filter (fun z=>wheel G z=q)).filter (fun z=>pivot G z=j)
    have hReadF (k : ℕ) (z : Fibre k) :
        ∃ (c : OffShortOldLocalReadback N a b G shared) (P : DegreeGateWord),
          c.q=q ∧ c.pivot=j ∧
          P.length=k ∧ degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) z.val.1 none P ∧
          degreeGateWordEnd z.val.1 P=c.f.val ∧
          z.val.2.1.1=P++c.leftWord ∧ z.val.2.1.2=P++c.rightWord ∧
          ∃ w,faceVerts z.val.2.2={c.x,c.y,w} ∧
            w∈offNativePairFootprint z.val.1 z.val.2.1.1 z.val.2.1.2 := by
      obtain ⟨hA,hj⟩ := Finset.mem_filter.mp z.property
      obtain ⟨hZ,hq⟩ := Finset.mem_filter.mp hA
      obtain ⟨c,P,hQ,hJ,hK,hLegal,hEnd,hL,hR,hOld⟩ := hOut G hg k z hZ
      exact ⟨c,P,hQ.trans hq,hJ.trans hj,hK,hLegal,hEnd,hL,hR,hOld⟩
    by_cases hAny : ∃ k∈range J,(Fibre k).Nonempty
    · obtain ⟨k₀,_,z₀,hz₀⟩ := hAny
      obtain ⟨c₀,_,hQ₀,hJ₀,_,_,_,_,_,_⟩ := hReadF k₀ ⟨z₀,hz₀⟩
      refine ⟨c₀.f,c₀.leftWord,c₀.rightWord,c₀.x,c₀.y,?_⟩
      intro k hk
      refine ⟨?_,?_,?_,?_⟩
      · intro z hz
        have hA := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
        exact (off_short_old_actual_selected_card_guard N d k a b L B G base shared z hA).2.2
      · intro z hz
        obtain ⟨c,P,hq,hj,hK,hLegal,hEnd,hL,hR,_⟩ := hReadF k ⟨z,hz⟩
        obtain ⟨hf,_,_,hW,hV⟩ := off_short_old_actual_cross_depth_key c c₀
          (hq.trans hQ₀.symm) (hj.trans hJ₀.symm)
        exact ⟨P,hK,hLegal,by rw [hEnd,hf],by rw [hL,hW],by rw [hR,hV]⟩
      · intro z
        obtain ⟨c,_,hq,hj,_,_,_,_,_,w,hW,hOld⟩ := hReadF k z
        obtain ⟨_,hx,hy,_,_⟩ := off_short_old_actual_cross_depth_key c c₀
          (hq.trans hQ₀.symm) (hj.trans hJ₀.symm)
        exact ⟨w,by rw [hW,hx,hy],hOld⟩
      · intro z hz
        exact off_short_old_selected_actual_cap N d k a b L B G base shared z
          ((Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1)
    · obtain ⟨e,he⟩ := (off_short_alias_actual_wheel_corridor N hN hGrid.1 i G hg).2.2.1
      refine ⟨⟨e,he⟩,[],[],0,0,?_⟩
      intro k hk
      have hEmpty : Fibre k=∅ :=
        Finset.not_nonempty_iff_eq_empty.mp (fun h=>hAny ⟨k,hk,h⟩)
      change (∀ z∈Fibre k,_) ∧ (∀ z∈Fibre k,_) ∧ (∀ z : Fibre k,_) ∧ (∀ z∈Fibre k,_)
      have impossible (z : DegreeGateHostMarkedObject) (hz : z ∈ Fibre k) : False := by
        rw [hEmpty] at hz
        exact Finset.not_mem_empty z hz
      exact ⟨fun z hz => (impossible z hz).elim,
        fun z hz => (impossible z hz).elim,
        fun z => (impossible z.val z.property).elim,
        fun z hz => (impossible z hz).elim⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

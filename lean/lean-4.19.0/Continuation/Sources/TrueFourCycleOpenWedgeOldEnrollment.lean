module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeCfgCompare
public import TrueFourCycleOpenWedgeNamedReplay
public import TrueFourCycleOpenWedgeCfgCompare
public import TrueFourCycleNativeLateOwnFiber
public import TrueFourCycleNativeCleanSixNamedReplay
@[expose] public section

/-! On each nonzero clean logical owner summand, all declared cone
labels were enrolled by the six **original** physical invocations.
Thus the old enrollment test in the unique-owner partition has no
extra integral cost. A named eager read alone is not enough. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B q n row L v m dOrd : ℕ}
variable {xs : Fin (L+1)↪ℕ} {ban : Finset Offer} {κ : ℝ}

def nativeConeOriginalSeen_open_wedge (v : ℕ) (xs : Fin (L+1)↪ℕ) : Finset ℕ :=
  {v,xs 0,xs (Fin.last L)}

set_option maxHeartbeats 20000000 in
theorem actual_clean_nonzero_cone_owner_enrolls_old_open_wedge
    (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (hV : ∀ i,v≠xs i) (hL : 2≤L) (hB : 0<B) (hq : q≤B)
    (phys : OfferType os≃Fin m) (ordinal : EffectiveScopedBase g os B ban≃Fin dOrd)
    (T : OfferType os) (x : ScopeKeys g os B ban Bool→ℝ)
    (u : EffectiveScopedBase g os B ban) :
    let P := actualPresentation Root g os B y.init
    let seed := conePathCore v xs
    let seen := conePathVertices v xs
    let Js := sixGroupedPhysicalStages phys T y.r y.t
    let U := scopedCatalogueAnswerHistory catalog seed ban q Js
    extraSnapshot P seed seen (U.run x).1=∅ →
    (∃ c a,Action.read c a∈(U.run x).1 ∧ logicalMarkerOf (Root:=Root) seed ban a=u) →
    rawMarkerOf ban u=T →
    declaredEffectiveCoreBrace ban phys ordinal q y.r y.t u x≠0 →
    seen⊆advance P (nativeConeOriginalSeen_open_wedge v xs) (U.run x).1 := by
  classical
  intro P seed seen Js U hClean hRead hRaw hNon
  let J := Js.map (fromScopedStage seed ban x)
  let orig := nativeConeOriginalSeen_open_wedge v xs
  have hLog : (U.run x).1=mixedTrace P q J := by
    change (U.run x).1=mixedTrace (actualPresentation Root g os B y.init) q
      (Js.map (fromScopedStage seed ban x))
    unfold U
    rw [←scopedTimedHistory_run_is_actual_mixed y.init seed ban q Js x,
      ←scopedCatalogueHistory_native seed ban q Js,←scoped_catalogue_answer_history_erase catalog seed ban q Js,
      mapOutcome_run]
  have hFocus₀ : (physicalCall (y.r 0)).focus={coneSpoke v xs 0} := by
    rw [y.literalRoots]
    simp [physicalCall,physicalFocus,rootCall,y.h0]
  have hFocus₁ : (physicalCall (y.r 1)).focus={coneSpoke v xs (Fin.last L)} := by
    rw [y.literalRoots]
    simp [physicalCall,physicalFocus,rootCall,y.h1]
  have hFocus₂ : (physicalCall (y.r 2)).focus={conePathClosure xs} := by
    rw [y.literalRoots]
    simp [physicalCall,physicalFocus,rootCall,y.h2]
  have hRoots₂ : y.r 2=rootCall (y.labels 2) {y.e₂} := by
    rw [y.literalRoots]
    simp
  have hCover (a b : ℕ) (ha : a∈orig) (hb : b∈orig) :
      coversFocus orig {edge a b} := by
    intro e he
    have hE := Finset.mem_singleton.mp he
    subst e
    by_cases hab : a≤b
    · rw [edge_of_le hab]
      exact ⟨ha,hb⟩
    · have hba : b≤a := (lt_of_not_ge hab).le
      simpa [edge,min_eq_right hba,max_eq_left hba] using And.intro hb ha
  have hStart : xs 0∈orig := by simp [orig,nativeConeOriginalSeen_open_wedge]
  have hLast : xs (Fin.last L)∈orig := by simp [orig,nativeConeOriginalSeen_open_wedge]
  have hAnchor : v∈orig := by simp [orig,nativeConeOriginalSeen_open_wedge]
  have hOrig (i : Fin 3) : coversFocus orig (P.data (y.r i)).focus := by
    fin_cases i
    · change coversFocus orig (physicalCall (y.r 0)).focus
      rw [hFocus₀]
      exact hCover v (xs 0) hAnchor hStart
    · change coversFocus orig (physicalCall (y.r 1)).focus
      rw [hFocus₁]
      exact hCover v (xs (Fin.last L)) hAnchor hLast
    · change coversFocus orig (physicalCall (y.r 2)).focus
      rw [hFocus₂]
      exact hCover (xs 0) (xs (Fin.last L)) hStart hLast
  have hJRoot (Z : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hZ : Z∈J) :
      ∃ i : Fin 3,Z.root=y.r i := by
    obtain ⟨j,hj,hEq⟩ := List.mem_map.mp hZ
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact ⟨sixSelectorRoot i,congrArg MixedJob.root hEq.symm⟩
  have hCh := mixedTrace_chronology P q J orig (fun z hz=>by
    obtain ⟨i,hi⟩ := hJRoot z hz
    rw [hi]
    exact hOrig i)
  let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
  let num := groupedClockOrdinal raw phys ordinal
  have hNon' : activePassiveBrace (num u)
      (routedBraceScore ban num q (y.r 0) (y.t 0))
      (routedBraceScore ban num q (y.r 1) (y.t 1))
      (routedBraceScore ban num q (y.r 2) (y.t 2))
      (ordinalMasterTape num x)≠0 := hNon
  have hReplay := clean_six_actual_owner_replays_all_named_invocations y.init seed seen ban
    y.canonical y.induced y.hBan phys ordinal u q hB hq y.r y.t
    (fun j=>(y.roots j).1) (fun j=>(y.roots j).2) y.singleFocus x
  have hMarkers := nonzero_open_brace_named_coverage_in_original_open_wedge y.init ban v xs hV hL
    y.tau y.tauVerts y.ban_iff_named x num (num u) q y.r y.t hFocus₀ hFocus₁
    (y.singleFocus 0) (y.singleFocus 1) y.e₂ y.h2 (y.labels 2) hRoots₂ (mixedTrace P q J)
  rw [hLog] at hClean hRead ⊢
  have hJ : Js=sixGroupedPhysicalStages phys (raw u) y.r y.t := by
    change sixGroupedPhysicalStages phys T y.r y.t=_
    have hMarker : raw u=T := hRaw
    rw [hMarker]
  have hTrace : mixedTrace P q J=
      mixedTrace (actualPresentation Root g os B y.init) q
        ((sixGroupedPhysicalStages phys (rawMarkerOf ban u) y.r y.t).map (fromScopedStage seed ban x)) := by
    change mixedTrace P q (Js.map (fromScopedStage seed ban x))=
      mixedTrace P q ((sixGroupedPhysicalStages phys (raw u) y.r y.t).map (fromScopedStage seed ban x))
    rw [hJ]
  have hReplay' : ∀ (j : Fin 6) (U : OfferType os),
      let s := (sixSelectorMode j).pick num (num.symm (num u))
      U∈projectedInvokes (routedNamedInvokeKey ban)
        (timed (masterScoreSelector x s∘realRoutedEffectiveKey (Root:=Root) ban)
          (realRoutedEffectiveCatalogue ban) (realRoutedEffectiveNext ban) q
          (.inl (y.r (sixSelectorRoot j))) (y.t (sixSelectorRoot j))).1 →
      ∃ c a,Action.invoke c a∈mixedTrace P q J ∧ a.2=U := by
    intro j U s hU
    have hC := hClean
    have hR := hRead
    rw [hTrace] at hC hR
    have hApply := hReplay hC hR j U
    specialize hApply (by simpa only [s,Equiv.symm_apply_apply] using hU)
    rw [←hTrace] at hApply
    exact hApply
  have hAll := hMarkers hReplay' hNon'
  exact actual_open_named_invokes_enroll_declared_vertices P hCh v xs (by omega)
    (fun j=>(y.tau j).val) y.tauVerts (fun j=>by
      obtain ⟨c,a,ha,he⟩ := hAll j
      exact ⟨c,a,ha,congrArg Subtype.val he⟩)

end
end JSP960.TrueFourCycle

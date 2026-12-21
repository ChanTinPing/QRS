module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkAtomClean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_native_root_fork_readback_nodup
    (N d L a b : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N))
    (r : DegreeGateHostMarkedObject) (hr : r∈offShortTrueRootForkRoster N d L a b G base) :
    let u := 1+a+b
    ∃ (x s y z : ℕ) (A B : List ℕ) (q : Fin (u+1)→Fin N),
      edge x s=r.1 ∧
      OffShortAliasRimTrace x s A r.2.1.1 ∧ OffShortAliasRimTrace x s B r.2.1.2 ∧
      A.length=a ∧ B.length=b ∧ (s::A).getLast?=some y ∧ (s::B).getLast?=some z ∧
      (x::s::A++B).Nodup ∧ faceVerts r.2.2={x,y,z} ∧ q∈offShortAliasFixedLiveWheelBank N u false ∧
      List.ofFn (fun i=>(q i).val)=x::offShortRootForkRim s A B ∧
      offShortAliasFixedSeed N u false q⊆G.toFinset := by
  intro u
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨hRootG,hLive,hLenA,hLenB,hNe,hW,hV,hCut⟩ :=
    off_short_true_root_fork_roster_literal N d L a b G base r hr
  obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hr
  have her : w.val=r := he
  subst r
  let C := degreeGateLayers T (degreeGateCoverStart w.val.1.1 w.val.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start w.val.1.1 w.val.1.2 base) d
  let K := offNativeSelectedMarkLift N d a b 0 G base w.val w.property
  have hInj : Set.InjOn C.φ (↑(offShortFormalPairSupport C hs K.t K.u K.ht K.hu) : Set ℕ) :=
    (Finset.mem_filter.mp hw).2.2.2.2
  have hType₁ : C.physical K.t=w.val.2.2 := congrArg Prod.snd K.addrLeft
  have hType₂ : C.physical K.u=w.val.2.2 := congrArg Prod.snd K.addrRight
  have hAdr₁ : degreeGateResourceAddress C hs (degreeGateBirthParent K.t) (C.live K.t K.ht).1=
      w.val.2.1.1 := congrArg Prod.fst K.addrLeft
  have hAdr₂ : degreeGateResourceAddress C hs (degreeGateBirthParent K.u) (C.live K.u K.hu).1=
      w.val.2.1.2 := congrArg Prod.fst K.addrRight
  have hDif : degreeGateBirthParent K.t≠degreeGateBirthParent K.u := by
    intro h
    apply hNe
    have hAddrCongr (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph) (heq : e=f) :
        degreeGateResourceAddress C hs e he=degreeGateResourceAddress C hs f hf := by
      subst f
      rfl
    exact hAdr₁.symm.trans ((hAddrCongr _ _ _ _ h).trans hAdr₂)
  have hK : ∀ j,¬DegreeGateSharedIndex
      (degreeGateResourceAddress C hs (degreeGateBirthParent K.t) (C.live K.t K.ht).1)
      (degreeGateResourceAddress C hs (degreeGateBirthParent K.u) (C.live K.u K.hu).1) j := by
    rw [hAdr₁,hAdr₂]; exact hCut
  obtain ⟨x,s,y,z,A,B,hRoot,hTraceA,hTraceB,hEndA,hEndB,hFace,hSeam,hNoA,hNoB,hND⟩ :=
    off_short_true_root_fork_chart_rim C hs (degree_gate_unique_top_layers T _ _ base d)
      K.t K.u K.ht K.hu (hType₁.trans hType₂.symm) hInj hDif hK
  rw [hType₁] at hFace hSeam
  change OffShortAliasRimTrace x s A
    (degreeGateResourceAddress C hs (degreeGateBirthParent K.t) (C.live K.t K.ht).1) at hTraceA
  change OffShortAliasRimTrace x s B
    (degreeGateResourceAddress C hs (degreeGateBirthParent K.u) (C.live K.u K.hu).1) at hTraceB
  rw [hAdr₁] at hTraceA
  rw [hAdr₂] at hTraceB
  have hSorted : w.val.1.1≤w.val.1.2 :=
    (physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp hRootG))).1.le
  have h0 := (degree_gate_layers_extends (degreeGateCoverStart w.val.1.1 w.val.1.2 base) T
    (Nat.zero_le d)).φ_eq 0 (by change 0<2; decide)
  have h1 := (degree_gate_layers_extends (degreeGateCoverStart w.val.1.1 w.val.1.2 base) T
    (Nat.zero_le d)).φ_eq 1 (by change 1<2; decide)
  have hRoot' : degreeGatePaintEdge C.φ (0,1)=w.val.1 := by
    unfold degreeGatePaintEdge
    rw [h0,h1]
    exact Prod.ext (min_eq_left hSorted) (max_eq_right hSorted)
  rw [hRoot'] at hRoot
  have hA : A.length=a := (off_short_alias_rim_trace_length x s A w.val.2.1.1 hTraceA).trans hLenA
  have hB : B.length=b := (off_short_alias_rim_trace_length x s B w.val.2.1.2 hTraceB).trans hLenB
  have hMin := off_short_true_root_fork_actual_min_length T d x s y z w.val.2.2
    A B _ _ hTraceA hTraceB hEndA hEndB hFace (hRoot ▸ hW) (hRoot ▸ hV) hNe
  have hSeed := off_short_actual_sigma_face_in_host N G w.val.2.2 hLive hSeam
  have hAll (P : DegreeGateWord) (hP : (P,w.val.2.2)∈degreeGateDirectRoster T d w.val.1 none) :
      ∀ p∈P,p.1∈T := by
    have hp := (degree_gate_direct_roster_spec T d w.val.1 none P w.val.2.2).mp hP
    -- The native word carries actual offer-bank membership at each birth.
    have hAux : ∀ (Q : DegreeGateWord) (e : Edge) (last : Option Offer),
        degreeGateAllowedWord T e last Q → ∀ p∈Q,p.1∈T := by
      intro Q
      induction Q with
      | nil => simp
      | cons q Q ih =>
        intro e last hQ p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact hQ.1
        · exact ih q.2 (some q.1) hQ.2.2.2.2.2 p hp
    exact hAux P w.val.1 none hp.1
  have hCode := off_short_true_root_fork_rim_live_code N G hG x s y z A B _ _
    (hRoot ▸ hRootG) hTraceA hTraceB (hAll _ hW) (hAll _ hV) hNoA hNoB hEndA hEndB hSeed hND hMin
  rw [hA,hB] at hCode
  obtain ⟨q,hq,hList,hBank⟩ := hCode
  have hPerm : (x::offShortRootForkRim s A B).Perm (x::s::A++B) := by
    unfold offShortRootForkRim
    exact ((List.reverse_perm (s::A)).append_right B).cons x
  have hFull : (x::s::A++B).Nodup := hPerm.nodup_iff.mp hND
  exact ⟨x,s,y,z,A,B,q,hRoot.symm,hTraceA,hTraceB,hA,hB,hEndA,hEndB,hFull,hFace,hq,hList,hBank⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

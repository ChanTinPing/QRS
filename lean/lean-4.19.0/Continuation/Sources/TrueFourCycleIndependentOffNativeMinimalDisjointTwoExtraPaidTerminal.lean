module

public import TrueFourCycleIndependentOffNativeMinimalDisjointFirstUnique
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Keep the exact witness supplied by the native paid-prefix builder.
Do not choose a new paid prefix for the second old label. -/
theorem off_native_actual_paid_chart_mark_two_extra
    (N s : ℕ) (A : Finset Offer) (G : Graph) (P₀ : ℕ → Option (ℕ×Bool)) (root : ℕ×ℕ)
    (J : List ((ℕ×ℕ)×ℕ)) (U : Finset ℕ) (label : ℕ) (t : Offer)
    (ends : DegreeGatePlanLabels N s → List ℕ → Edge×Edge)
    (Uformal : Finset ℕ) (φ : ℕ→ℕ) (D r : ℕ)
    (hSize : Uformal.card=J.length+2) (hBound : J.length≤D)
    (hFull : insert root.1 (insert root.2 (J.map Prod.snd).toFinset)=Uformal.image φ)
    (hDef : r≤Uformal.card-(Uformal.image φ).card)
    (first : Edge) (paidEdges : Finset Edge)
    (u v : ℕ) (huv : u≠v) (hu : u∈U) (hv : v∈U) (hLive2 : canonicalEdge u v∈G)
    (hNe2 : canonicalEdge u v≠first) (hOut2 : canonicalEdge u v∉paidEdges)
    (hPaid : OffNativeActualPaidChordResult N s P₀ G U J root label first paidEdges)
    (hReplay : degreeGateHostPlanReplay root P₀ (J.map Prod.snd)=J)
    (hBirth : ∀ z ∈ J, z.2∈degreeGateHostBirthOptions (liveProposals A G) z.1.1 z.1.2)
    (ht : t∈liveProposals A G)
    (hEnds : ∀ I : DegreeGatePlanLabels N s, degreeGateCountRoot I=root →
      let E := ends I (J.map Prod.snd)
      canonicalEdge E.1.1 E.1.2∈t.edges ∧ canonicalEdge E.2.1 E.2.2∈t.edges) :
    ∃ x y : Edge, ∃ I : DegreeGatePlanLabels N s, ∃ Q : List DegreeGateCompletionSlot,
      x.1<x.2 ∧ x.2<s+2 ∧ x∉degreeGateSlotTemplate (degreeGateSymbolicParents P₀ s) ∧
      y.1<y.2 ∧ y.2<s+2 ∧ y≠x ∧ y∉degreeGateSlotTemplate (degreeGateSymbolicParents P₀ s) ∧
      degreeGateCountRoot I=root ∧ Q.count .repeated=r ∧ Q.count .fresh+r=J.length-s ∧
      (I,J.map Prod.snd,t)∈offNativeActualMultiRepeatTwoChordInventory N s D A Q P₀ x y
        (degreeGateCountReplayParent P₀) degreeGateCountPrefix
        (fun g L => let F := ends g L
                    (liveProposals A G).filter fun y =>
                      canonicalEdge F.1.1 F.1.2∈y.edges ∧ canonicalEdge F.2.1 F.2.2∈y.edges) G := by
  obtain ⟨x,I,hx,hxN,hX,hMem,hImg,hPr,hRt,⟨z,hz,_,hZ⟩,hChord,hPaidEdges⟩ := hPaid
  have hSL := (List.getElem?_eq_some_iff.mp hz).choose
  have hz' : J[s]=z := (List.getElem?_eq_some_iff.mp hz).choose_spec
  have hOld : J[s].2∈(univ : Finset (Fin (s+2))).image (fun i=>(I i).val) := hz'.symm ▸ hZ
  have hCom := degree_gate_host_replayed_completion (liveProposals A G) P₀ root J s
    ((univ : Finset (Fin (s+2))).image (fun i=>(I i).val)) hSL hReplay hBirth hOld
  have hS : degreeGateCountPrefix I = (J.map Prod.snd).take s := by
    rw [←List.map_take]
    exact hPr
  have hR : degreeGateCountRoot I=root := hRt
  let V := (univ : Finset (Fin (s+2))).image (fun i=>(I i).val)
  let W := (J.drop s).map Prod.snd
  let Q₀ := degreeGateHostRepeatedTail (J.length-s-1)
  have hO : degreeGateCountPrefix I++W=J.map Prod.snd := by
    rw [hS,←List.map_take,←List.map_append,List.take_append_drop]
  have hW : W.length=J.length-s := by simp [W]
  have hQ₀ : Q₀.length=W.length := by
    unfold Q₀ degreeGateHostRepeatedTail
    simp only [List.length_cons,List.length_replicate,hW]
    omega
  have hSlen : (degreeGateCountPrefix I).length=s := by simp [degreeGateCountPrefix]
  have hWin : (degreeGateCountPrefix I).length+W.length≤D := by omega
  have hVcard : V.card=s+2 := off_native_paid_prefix_value_card P₀ x G I hMem
  have hFull' : insert root.1 (insert root.2 (J.map Prod.snd).toFinset)=Uformal.image φ := hFull
  obtain ⟨hPrefix,hPainting⟩ := off_native_paid_chart_paint I J root.1 root.2 Uformal φ hR hPr hFull'
  have hDebt := off_native_painted_defect_is_completion_debt Uformal φ V (degreeGateCountPrefix I) W
    hPrefix (by omega) hPainting
  have hInv : (I,degreeGateCountPrefix I++W,t)∈
      degreeGateHostActualRepeatedInventory N s A Q₀ P₀ x (degreeGateCountReplayParent P₀)
        degreeGateCountPrefix ends G := by
    rw [hO]
    apply mem_biUnion.mpr
    refine ⟨I,hMem,?_⟩
    apply mem_biUnion.mpr
    refine ⟨J.map Prod.snd,?_,?_⟩
    · have hParent : degreeGateCountReplayParent P₀ I =
          (fun L => degreeGateHostPlanParent root P₀ (degreeGateHostPlanReplay root P₀ L)) := by
        funext L
        exact congrArg (fun root => degreeGateHostPlanParent root P₀ (degreeGateHostPlanReplay root P₀ L)) hR
      simpa only [Q₀,hParent,hS] using hCom
    · exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,hEnds I hR⟩,rfl⟩
  obtain ⟨Q,hQ1,hQ2,hStock⟩ := off_native_actual_multi_repeat_inventory_retag N s D A G Q₀ P₀ x
    (degreeGateCountReplayParent P₀) degreeGateCountPrefix ends I W t r hInv hQ₀ hWin (hDebt.symm ▸ hDef)
  rw [hO] at hStock
  have hNe' : canonicalEdge u v≠canonicalEdge (degreeAuxFill I x.1) (degreeAuxFill I x.2) := by
    change canonicalEdge u v≠degreeGatePaintEdge (degreeAuxFill I) x
    rwa [hChord]
  obtain ⟨y,hy,hyN,hyNe,hyOut,hStock'⟩ :=
    off_native_actual_paid_inventory_add_second_chord N s D A G Q P₀ x
      (degreeGateCountReplayParent P₀) degreeGateCountPrefix _ I (J.map Prod.snd) t hStock
      u v huv (hImg.symm ▸ hu) (hImg.symm ▸ hv) hLive2 hNe' (hPaidEdges.symm ▸ hOut2)
  exact ⟨x,y,I,Q,hx,hxN,hX,hy,hyN,hyNe,hyOut,hR,hQ1,hW ▸ hQ2,hStock'⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

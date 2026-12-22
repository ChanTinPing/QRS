module

public import CriticalQueryTrueResidualForestNativeCorePlantedPacketCanvas
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_planted_canvas_lift_relabel {r k : ℕ} (h : k≤r)
    (E : Finset (Fin k×Fin k)) :
    forestPlantedCoreCanvasRelabel (nativeCanvasLift h E)=
      mapLaw (uniformlyRelabelPairs (forestPlaceOrdinalPairs E (Fin.castLEEmb h)))
        (fun F=>some (⟨k,Nat.lt_succ_of_le h⟩,F)) := by
  unfold forestPlantedCoreCanvasRelabel uniformlyRelabelPairs
  rw [map_comp_law]
  rfl

set_option maxHeartbeats 2300000 in
theorem forest_planted_eager_canvas_is_labelled_clean_core
    (G : SimpleGraph V) [DecidableRel G.Adj] (K X : Finset V)
    (k W n r : ℕ) (hk : k≤((univ:Finset V)\K).card)
    (hX : X∈((univ:Finset V)\K).powersetCard k) (hR : (K∪X).card=r)
    (d : V) (hCap : ∀ x,(neighbors G x).card≤W+2)
    (hFinish : (forestPlantedReachSet G (K∪X) K).card≤n) :
    let T := forestPlantedCursor K k hk
    let h := finalHistory n [] (forestPlantedEagerTape G T (K∪X) n)
    let F := canonicalHistory G T h
    let E₀ := literalInducedPairs G K
    literalInducedPairs G F.state.processed=
      E₀∪symmetrizeOrderedPairs (forestPlantedHistoryParentPairs G T h) →
    ∃ hb : F.state.processed.card≤r,
      forestPlantedCoreCanvasRelabel (forestPlantedCoreCanvas r W n
        (forestPlantedSeedOrdinalPairs K.toList d E₀) K.card
        (mapPath (forestPlantedArrivalCount W) n (forestPlantedEagerTape G T X n)))=
      mapLaw (uniformlyRelabelPairs
        (readEnumerationPairs (Subtype.val ∘ nativeSampleEquiv (K∪X) d r hR)
          (literalInducedPairs G F.state.processed)))
        (fun E=>some (⟨F.state.processed.card,Nat.lt_succ_of_le hb⟩,E)) := by
  intro T h F E₀ hClean
  let S := K∪X
  let B := forestPlantedHistoryBirths K.toList h
  let D := forestPlantedHistoryFrame K.toList.length W h
  let R := forestPlantedSeedOrdinalPairs K.toList d E₀
  have hXS := (mem_powersetCard.mp hX).1
  have hXcard := (mem_powersetCard.mp hX).2
  have hKS : K⊆S := subset_union_left
  have hTX : T.state.unseen=univ\K := by simp [T,forestPlantedCursor,forestPlantedFIFOState]
  have hXEq : S∩(univ\K)=X := by
    ext y
    by_cases hY : y∈X
    · have he := hXS hY
      simp [S,hY,(mem_sdiff.mp he).2]
    · simp [S,hY]
  have hQ : T.quota=(S∩T.state.unseen).card := by
    rw [hTX,hXEq]
    exact hXcard.symm
  have hQ' : k=(S∩((univ:Finset V)\K)).card := by rw [hXEq,hXcard]
  have hStart : active T.state.queue=K.toList := by simp [T,forestPlantedCursor,forestPlantedFIFOState,active]
  have hEmpty : T.state.processed=∅ := rfl
  have hI : liveInvariant G S T.state := forest_planted_fifo_start G univ S K.toList
    K.nodup_toList (by simpa using hKS) (subset_univ _)
  have hHist : ForestPlantedEagerHistory G T S h := forest_planted_eager_tape_history G T S n [] (.nil)
  have hLen : h.length=n := by
    have he : ∀ (j : ℕ) (f : List (Arrival (V:=V))) (u : Path (Arrival (V:=V)) j),
        (finalHistory j f u).length=f.length+j := by
      intro j
      induction j with
      | zero => simp [finalHistory]
      | succ j ih =>
        intro f u
        rw [finalHistory,ih,List.length_cons]
        omega
    simpa only [h,List.length_nil,zero_add] using he n [] (forestPlantedEagerTape G T S n)
  have hClosed : active F.state.queue=[] :=
    forest_planted_small_reach_finishes G K S hKS k hk hQ' hHist (hLen.symm ▸ hFinish)
  have hSeed (e : V×V) (he : e∈E₀) : e.1∈K.toList∧e.2∈K.toList := by
    have hh := mem_product.mp (mem_filter.mp he).1
    simpa using hh
  obtain ⟨hNo,hSupport,hD,hEdges⟩ := forest_planted_clean_closed_decoration_decode
    G T S K.toList d W hStart hEmpty hI hQ hCap hHist hClosed E₀ hSeed hClean
  change B.Nodup at hNo
  change B.toFinset=F.state.processed at hSupport
  change D.known=B.length at hD
  have hCard : D.known=F.state.processed.card := by
    rw [hD,←hSupport,List.toFinset_card_of_nodup hNo]
  obtain ⟨_,ys,hRun,_,_⟩ := forest_planted_eager_history_legal G T S hQ hHist
  have hSub : F.state.processed⊆S :=
    (hRun.discovered_positive_and_roots G S hI
      (by rw [hEmpty]; exact empty_subset _)
      (by simp [T,forestPlantedCursor,forestPlantedFIFOState,oldActive,active])).1
  have hSize : F.state.processed.card≤r := (card_le_card hSub).trans_eq hR
  have hSizeD : D.known≤r := hCard ▸ hSize
  let Pairs := forestPlantedDecoratedOrdinalPairs R D
  let f : Fin D.known→V := fun i=>B.getD i.val d
  have hf : Function.Injective f := by
    intro i j he
    have h1 : i.val<B.length := hD ▸ i.isLt
    have h2 : j.val<B.length := hD ▸ j.isLt
    let i' : Fin B.length := ⟨i.val,h1⟩
    let j' : Fin B.length := ⟨j.val,h2⟩
    have hh : B.getD i'.val d=B.getD j'.val d := he
    exact Fin.ext (congrArg (fun i : Fin B.length=>i.val) (getD_fin_of_nodup_injective B d hNo hh))
  have hF (i : Fin D.known) : f i∈F.state.processed := by
    rw [←hSupport]
    apply List.mem_toFinset.mpr
    have hi : i.val<B.length := hD ▸ i.isLt
    simp only [f,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  let : Fintype (Fin D.known↪Fin r) := Fintype.ofFinite _
  let : Nonempty (Fin D.known↪Fin r) := ⟨Fin.castLEEmb hSizeD⟩
  have he := forest_clean_labelled_kernel_of_enumerated_core G S F.state.processed r D.known d
    hR hSub f hf hF Pairs hEdges
  have hTape : forestPlantedEagerTape G T X n=forestPlantedEagerTape G T S n :=
    forest_planted_eager_unseen G T X S (by rw [hTX,hXEq,inter_eq_left.mpr hXS]) n
  refine ⟨hSize,?_⟩
  rw [hTape]
  unfold forestPlantedCoreCanvas
  rw [forest_planted_ordinal_from_eager_tape G T S]
  have hKD : K.card=K.toList.length := (length_toList K).symm
  rw [hKD]
  change forestPlantedCoreCanvasRelabel (if hk : D.known≤r then nativeCanvasLift hk Pairs else none)=_
  rw [dite_eq_left hSizeD,forest_planted_canvas_lift_relabel hSizeD,
    forest_uniform_label_decoration_placement Pairs (Fin.castLEEmb hSizeD),←he]
  congr 1
  funext E
  congr 2
  exact Fin.ext hCard

#print axioms forest_planted_eager_canvas_is_labelled_clean_core
end
end JSP960.CriticalQuery.FixedSample

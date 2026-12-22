module

public import BookPrivateCavitySameMStaticObservedCanonicalTransfer
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

theorem canonicalColour_exclusive_support {k : ℕ} (G : StaticParityGraphType V k) :
    xorRowsSupport (canonicalColourRows G.1)=rowExclusiveSupport (decodedRootRows G.1) := by
  ext x
  have hh := parityCanonical_xorTip_iff G x
  unfold xorTip at hh
  simp only [xorRowsSupport,rowExclusiveSupport,Finset.mem_filter,Finset.mem_univ,true_and]
  simp [canonicalColourRows,hh.symm,ne_comm]

theorem canonicalColour_component_literal {k : ℕ} (G : StaticParityGraphType V k) :
    literalRowComponent (parityGraphOutside G) (canonicalColourRows G.1) (parityGraphOutside_sym G)
      (parityGraphOutside_loop G)=rowXorComp (parityGraphOutside G) (decodedRootRows G.1)
        (parityGraphOutside_sym G) (parityGraphOutside_loop G) := by
  unfold literalRowComponent rowXorComp neighborComponent
  have hR := canonicalColour_exclusive_support G
  have he (x : V) : rowExclusive (rowBoolState (canonicalColourRows G.1)) x↔rowExclusive (decodedRootRows G.1) x := by
    rw [rowBoolState_exclusive]
    have h := congrArg (fun R : Finset V=>x∈R) hR
    exact Iff.of_eq (by simpa [xorRowsSupport,rowExclusiveSupport] using h)
  have hG : neighborSimpleGraph (rowXorNeighbors (parityGraphOutside G) (rowBoolState (canonicalColourRows G.1)))
      (rowXorNeighbors_symm _ _ (parityGraphOutside_sym G)) (rowXorNeighbors_loopless _ _ (parityGraphOutside_loop G)) =
      neighborSimpleGraph (rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1))
      (rowXorNeighbors_symm _ _ (parityGraphOutside_sym G)) (rowXorNeighbors_loopless _ _ (parityGraphOutside_loop G)) := by
    ext x y
    change y∈rowXorNeighbors _ _ x↔y∈rowXorNeighbors _ _ x
    rw [mem_rowXorNeighbors,mem_rowXorNeighbors,he x,he y]
  exact congrArg (fun H : SimpleGraph V=>fun x=> (H.connectedComponentMk x).out) hG

noncomputable local instance (w : (I×Bool)↪(V⊕Bool)) : Fintype (rootOutside w) :=
  @Subtype.fintype _ _ (fun _=>Classical.propDecidable _) _

local instance (w : (I×Bool)↪(V⊕Bool)) : DecidableEq (rootOutside w) := by
  unfold rootOutside; infer_instance

def exteriorBlockEmbedding (w : (I×Bool)↪(V⊕Bool)) : rootOutside w ↪ (V⊕Bool) :=
  ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem exteriorBlockEmbedding_excludes (w : (I×Bool)↪(V⊕Bool)) (i : I) (x : rootOutside w) :
    exteriorBlockEmbedding w x≠w (i,false) ∧ exteriorBlockEmbedding w x≠w (i,true) := by
  constructor
  · exact fun h=>x.2 ⟨(i,false),h.symm⟩
  · exact fun h=>x.2 ⟨(i,true),h.symm⟩

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem exteriorBlockEmbedding_covers_tips (A : (V⊕Bool) → (V⊕Bool) → Bool)
    (w : (I×Bool)↪(V⊕Bool)) (hEmpty : ∀ a b,A (w a) (w b)=false) (i : I) (z : V⊕Bool)
    (hz : xorTip A (w (i,false)) (w (i,true)) z) : z∈Set.range (exteriorBlockEmbedding w) := by
  have hExt : z∉Set.range w := by
    rintro ⟨a,rfl⟩
    exact hz.2.2 ((hEmpty _ _).trans (hEmpty _ _).symm)
  exact ⟨⟨z,hExt⟩,rfl⟩

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem exteriorBlockEmbedding_project (A : (V⊕Bool) → (V⊕Bool) → Bool)
    (w : (I×Bool)↪(V⊕Bool)) (i : I) :
    projectedPairExterior A (exteriorBlockEmbedding w)=blockExterior A w ∧
    projectedPairRows A (w (i,false)) (w (i,true)) (exteriorBlockEmbedding w)=blockRow A w i := by
  refine ⟨rfl,?_⟩
  funext b x
  cases b <;> rfl

theorem actual_blockRoot_cross_drop {k : ℕ} (G : StaticParityGraphType V k)
    (w : (I×Bool)↪(V⊕Bool)) (hEmpty : ∀ a b,G.1 (w a) (w b)=false)
    (i : I) (D : ℝ)
    (hC : ∀ u v,u≠v → (∑ z,(if G.1 u z then (1:ℝ) else 0)*(if G.1 v z then 1 else 0))≤D) :
    let A := blockExterior G.1 w
    let r := blockRow G.1 w
    let m := physicalColorCenter G.1
    |rootCrossColor G.1 m (w (i,false)) (w (i,true)) (staticActualComp G (w (i,false)) (w (i,true))) -
      rowCrossPayoff (literalRowComponent A (r i) (fun x y=>G.2.1 x.1 y.1) (fun x=>G.2.2.1 x.1))
        (reducedSamplePairWeight A m) (r i)|≤8*(Fintype.card I:ℝ)*D^2 := by
  dsimp only
  let e := exteriorBlockEmbedding w
  let A := blockExterior G.1 w
  let r := blockRow G.1 w
  let m := physicalColorCenter G.1
  let u := w (i,false)
  let v := w (i,true)
  let C := literalRowComponent A (r i) (fun x y=>G.2.1 x.1 y.1) (fun x=>G.2.2.1 x.1)
  have hF : rootCrossColor G.1 m u v (staticActualComp G u v)=
      rowCrossPayoff C (fullSamplePairWeight A r i m) (r i) := by
    change rootCrossColor G.1 m u v (physicalXorComp G.1 u v G.2.1 G.2.2.1)=_
    rw [projected_rootCrossColor_exact G.1 u v e G.2.1 G.2.2.1 (exteriorBlockEmbedding_excludes w i)
      (exteriorBlockEmbedding_covers_tips G.1 w hEmpty i)]
    have he := exteriorBlockEmbedding_project G.1 w i
    apply rowCrossPayoff_rewrite_graph _ _ _ _ _ _ _ _ _ _ he.1 he.2
    funext xy
    unfold tipPairWeight fullSamplePairWeight
    congr 1
    have ht := exteriorCodegree_reindex_bool (rootBlockHostEquiv w) G.1
      (Sum.inl (i,false)) (Sum.inl (i,true)) (Sum.inr xy.1) (Sum.inr xy.2)
    rw [emptyRootBlock_exact G.1 w G.2.1 hEmpty,rootBlockHostEquiv_apply_root,rootBlockHostEquiv_apply_root,
      rootBlockHostEquiv_apply_outside,rootBlockHostEquiv_apply_outside] at ht
    exact ht.symm
  rw [hF]
  exact physical_dropped_crossPayoff_from_codegree G.1 w i C m D hC

omit [Fintype I] [DecidableEq I] in
theorem blockExterior_codegree_le_full (A : (V⊕Bool) → (V⊕Bool) → Bool)
    (w : (I×Bool)↪(V⊕Bool)) (x y : rootOutside w) :
    reducedCodegree (blockExterior A w) x y ≤
      ∑ z,(if A x.1 z then (1:ℝ) else 0)*(if A y.1 z then 1 else 0) := by
  classical
  let e := exteriorBlockEmbedding w
  let f (z : V⊕Bool) := (if A x.1 z then (1:ℝ) else 0)*(if A y.1 z then 1 else 0)
  calc
    _ ≤ ∑ z : rootOutside w,f (e z) := by
      unfold reducedCodegree
      apply Finset.sum_le_sum
      intro z _
      split
      · rfl
      · exact mul_nonneg (by split <;> norm_num) (by split <;> norm_num)
    _ = ∑ z∈(Finset.univ : Finset (rootOutside w)).map e,f z := (Finset.sum_map ..).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _=>by unfold f; positivity)

omit [Fintype I] [DecidableEq I] in
theorem physicalBlockVarianceGate_of_geometry {k : ℕ} (G : StaticParityGraphType V k)
    (w : (I×Bool)↪(V⊕Bool)) (hEmpty : ∀ a b,G.1 (w a) (w b)=false)
    (D M χ : ℝ) (hM : 0≤M) (hm : |physicalColorCenter G.1|≤1)
    (hC : ∀ u v,u≠v → (∑ z,(if G.1 u z then (1:ℝ) else 0)*(if G.1 v z then 1 else 0))≤D)
    (hSize : ∀ u v,u≠v → ∀ j,restrictedComponentSize (physicalTipSupport G.1 u v)
      (physicalXorComp G.1 u v G.2.1 G.2.2.1) j≤M)
    (hSus : ∀ u v,u≠v → restrictedComponentSquareMass (physicalTipSupport G.1 u v)
      (physicalXorComp G.1 u v G.2.1 G.2.2.1)≤χ) :
    LiteralBlockVarianceGate w (D+1) M χ G := by
  refine ⟨hEmpty,?_,?_,?_⟩
  · intro i xy _ _ hxy
    have hFl : xy.1.1≠xy.2.1 := fun he=>hxy (Subtype.ext he)
    have hCd := (blockExterior_codegree_le_full G.1 w xy.1 xy.2).trans (hC _ _ hFl)
    have hN : 0≤reducedCodegree (blockExterior G.1 w) xy.1 xy.2 := by
      unfold reducedCodegree
      apply Finset.sum_nonneg
      intro z _
      split
      · unfold edgeWeight; positivity
      · exact le_rfl
    unfold reducedSamplePairWeight
    have hAbs := abs_sub_le (reducedCodegree (blockExterior G.1 w) xy.1 xy.2) 0 (physicalColorCenter G.1)
    simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg hN] at hAbs
    exact hAbs.trans (add_le_add hCd hm)
  · intro i j
    let e := exteriorBlockEmbedding w
    let u := w (i,false)
    let v := w (i,true)
    have hUV : u≠v := fun h=>Bool.false_ne_true (congrArg Prod.snd (w.injective h))
    have h := projectedPair_cap_from_full G.1 u v e G.2.1 G.2.2.1 (exteriorBlockEmbedding_excludes w i)
      (exteriorBlockEmbedding_covers_tips G.1 w hEmpty i) M hM (hSize u v hUV) j
    exact h
  · intro i
    let e := exteriorBlockEmbedding w
    let u := w (i,false)
    let v := w (i,true)
    have hUV : u≠v := fun h=>Bool.false_ne_true (congrArg Prod.snd (w.injective h))
    exact (projectedPair_susceptibility G.1 u v e G.2.1 G.2.2.1 (exteriorBlockEmbedding_excludes w i)
      (exteriorBlockEmbedding_covers_tips G.1 w hEmpty i)).le.trans (hSus u v hUV)

theorem canonicalColourVarianceGate_of_bounds {k : ℕ} (G : StaticParityGraphType V k)
    (D χ : ℝ) (hm : |physicalColorCenter G.1|≤1)
    (hC : ∀ u v,u≠v → (∑ z,(if G.1 u z then (1:ℝ) else 0)*(if G.1 v z then 1 else 0))≤D)
    (hχ : trueRowSusceptibility G≤χ) :
    CanonicalColourVarianceGate (D+1) χ G := by
  refine ⟨?_,?_⟩
  · intro xy _ _ hxy
    unfold reducedSamplePairWeight
    rw [←canonical_exteriorCodegree_reduced]
    let x : V⊕Bool := Sum.inl xy.1
    let y : V⊕Bool := Sum.inl xy.2
    let W := exteriorCodegree (edgeWeight G.1) (Sum.inr false) (Sum.inr true) x y
    have hxy' : x≠y := fun he=>hxy (Sum.inl.inj he)
    have hW : 0≤W := by
      unfold W exteriorCodegree
      exact Finset.sum_nonneg fun _ _=>by split <;> simp [edgeWeight,apply_ite]
    have hWd : W≤D := by
      refine (?_ : W≤∑ z,(if G.1 x z then (1:ℝ) else 0)*(if G.1 y z then 1 else 0)).trans (hC _ _ hxy')
      unfold W exteriorCodegree
      apply Finset.sum_le_sum
      intro z _
      split
      · rfl
      · positivity
    change |W-physicalColorCenter G.1|≤D+1
    have hAbs := abs_sub_le W 0 (physicalColorCenter G.1)
    simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg hW] at hAbs
    exact hAbs.trans (add_le_add hWd hm)
  · rw [canonicalColour_exclusive_support,canonicalColour_component_literal]
    exact hχ

theorem staticCommon_root_cross_second {k : ℕ} (hk : k<2) 
    (P : StaticParityGraphType V k → ℝ) (hP : ∀ G,0≤P G) (hTot : ∑ G,P G≤1)
    (kept : StaticParityGraphType V k → Bool) {u v : V⊕Bool} (hUV : u≠v)
    (B χ : ℝ) (hB : 0≤B)
    (hKeep : ∀ G,kept G=true→CanonicalColourVarianceGate B χ (rootPairRelabel G v u)) :
    staticCommonGatedMoment P kept (fun G=>(rootCrossColor G.1 (physicalColorCenter G.1) u v (staticActualComp G u v))^2)≤
      8*B^2*χ^2 := by
  classical
  let e := staticRootPerm v u
  let E := relabelStaticGraphEquiv (k:=k) e
  let P' := P ∘ E.symm
  let K (G : StaticParityGraphType V k) := kept (E.symm G)
  let f (G : StaticParityGraphType V k) := if K G then (canonicalCrossPayoff G)^2 else 0
  have ht : (∑ G,P' G)≤1 := (E.symm.sum_comp P).trans_le hTot
  have hK (G : StaticParityGraphType V k) (hG : K G=true) : CanonicalColourVarianceGate B χ G := by
    have h := hKeep (E.symm G) hG
    change CanonicalColourVarianceGate B χ (E (E.symm G)) at h
    rwa [E.apply_symm_apply] at h
  have h := staticCommon_canonical_colour_second hk B χ hB P' (fun G=>hP (E.symm G)) ht K hK
  have h' : (∑ G,staticCommonMass P' G*f G)≤8*B^2*χ^2 := by
    refine le_trans (le_of_eq ?_) h
    unfold staticCommonGatedMoment
    apply Finset.sum_congr rfl
    intro G _
    cases hG : K G <;> simp [f,hG]
  rw [show P'=P ∘ (relabelStaticGraphEquiv e).symm by rfl,staticCommon_weighted_relabel] at h'
  refine le_trans (le_of_eq ?_) h'
  unfold staticCommonGatedMoment
  apply Finset.sum_congr rfl
  intro G _
  have hh : E.symm (relabelStaticGraph e G)=G := E.symm_apply_apply G
  simp only [f,K,hh]
  have he:=virtualPair_actual_canonical_score G hUV
  change rootCrossColor G.1 (physicalColorCenter G.1) u v (staticActualComp G u v)=
    canonicalCrossPayoff (relabelStaticGraph e G) at he
  rw [he]
  cases kept G <;> simp

end JSP960.BookPrivateCavity.SameM

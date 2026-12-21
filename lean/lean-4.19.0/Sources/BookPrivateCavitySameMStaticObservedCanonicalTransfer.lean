module

public import BookPrivateCavitySameMStaticObservedCrossGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem exteriorCodegree_reindex_bool {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X≃Y) (A : Y → Y → Bool) (u v x y : X) :
    exteriorCodegree (edgeWeight (fun a b=>A (e a) (e b))) u v x y =
      exteriorCodegree (edgeWeight A) (e u) (e v) (e x) (e y) := by
  unfold exteriorCodegree
  rw [←e.sum_comp
    (fun z=>if z≠e u ∧ z≠e v ∧ z≠e x ∧ z≠e y then edgeWeight A (e x) z*edgeWeight A (e y) z else 0)]
  simp only [e.injective.ne_iff,edgeWeight]

noncomputable def pairCanonicalExteriorEmbedding (u v : V⊕Bool) : V↪(V⊕Bool) :=
  ⟨fun x=>(staticRootPerm v u).symm (Sum.inl x),
    (staticRootPerm v u).symm.injective.comp Sum.inl_injective⟩

omit [Fintype V] in
theorem pairCanonicalExteriorEmbedding_excludes {u v : V⊕Bool} (huv : u≠v) (x : V) :
    pairCanonicalExteriorEmbedding u v x≠u ∧ pairCanonicalExteriorEmbedding u v x≠v := by
  let e := staticRootPerm v u
  have hu := staticRootPerm_second v u
  have hv := staticRootPerm_first huv.symm
  constructor
  · intro h
    have hh := congrArg e h
    change e (e.symm (Sum.inl x))=e u at hh
    rw [e.apply_symm_apply,hu] at hh
    exact Sum.noConfusion hh
  · intro h
    have hh := congrArg e h
    change e (e.symm (Sum.inl x))=e v at hh
    rw [e.apply_symm_apply,hv] at hh
    exact Sum.noConfusion hh

omit [Fintype V] in
theorem pairCanonicalExteriorEmbedding_covers_tips (A : (V⊕Bool) → (V⊕Bool) → Bool)
    {u v : V⊕Bool} (huv : u≠v) (z : V⊕Bool) (hz : xorTip A u v z) :
    z∈Set.range (pairCanonicalExteriorEmbedding u v) := by
  let e := staticRootPerm v u
  cases he : e z with
  | inl x => exact ⟨x,congrArg e.symm he.symm |>.trans (e.symm_apply_apply z)⟩
  | inr b =>
    cases b
    · exact False.elim (hz.1 (e.injective (he.trans (staticRootPerm_second v u).symm)))
    · exact False.elim (hz.2.1 (e.injective (he.trans (staticRootPerm_first huv.symm).symm)))

theorem projectedCanonicalRows_exact {k : ℕ} (G : StaticParityGraphType V k)
    {u v : V⊕Bool} (huv : u≠v) :
    projectedPairExterior G.1 (pairCanonicalExteriorEmbedding u v)=parityGraphOutside (rootPairRelabel G v u) ∧
    projectedPairRows G.1 u v (pairCanonicalExteriorEmbedding u v)=canonicalColourRows (rootPairRelabel G v u).1 := by
  let e := staticRootPerm v u
  let H := rootPairRelabel G v u
  refine ⟨?_,?_⟩
  · funext x y
    exact (parityGraphOutside_apply H x y).symm
  · funext b x
    change G.1 (if b then v else u) (e.symm (Sum.inl x))=G.1 (e.symm (Sum.inr b)) (e.symm (Sum.inl x))
    have hu : e.symm (Sum.inr false)=u := e.symm_apply_eq.mpr (staticRootPerm_second v u).symm
    have hv : e.symm (Sum.inr true)=v := e.symm_apply_eq.mpr (staticRootPerm_first huv.symm).symm
    cases b <;> simp [hu,hv]
    
theorem canonical_exteriorCodegree_reduced {k : ℕ} (G : StaticParityGraphType V k) (x y : V) :
    exteriorCodegree (edgeWeight G.1) (Sum.inr false) (Sum.inr true) (Sum.inl x) (Sum.inl y)=
      reducedCodegree (parityGraphOutside G) x y := by
  classical
  unfold exteriorCodegree reducedCodegree
  rw [Fintype.sum_sum_type]
  have he (z : V) :
      (if (Sum.inl z : V⊕Bool) ≠ (Sum.inr false : V⊕Bool) ∧ (Sum.inl z : V⊕Bool) ≠ Sum.inr true ∧
          (Sum.inl z : V⊕Bool) ≠ Sum.inl x ∧ (Sum.inl z : V⊕Bool) ≠ Sum.inl y then edgeWeight G.1 (Sum.inl x) (Sum.inl z)*
        edgeWeight G.1 (Sum.inl y) (Sum.inl z) else 0) =
      edgeWeight (parityGraphOutside G) x z*edgeWeight (parityGraphOutside G) y z := by
    by_cases hx : z=x
    · subst z
      simp [edgeWeight,parityGraphOutside_loop]
    · by_cases hy : z=y
      · subst z
        simp [edgeWeight,parityGraphOutside_loop]
      · simp [hx,hy,edgeWeight,parityGraphOutside_apply]
  simp_rw [he]
  have hZ : ∀ b : Bool, ¬(Sum.inr b ≠ (Sum.inr false : V⊕Bool) ∧ (Sum.inr b : V⊕Bool) ≠ Sum.inr true ∧
      Sum.inr b ≠ Sum.inl x ∧ (Sum.inr b : V⊕Bool) ≠ Sum.inl y) := by intro b; cases b <;> simp
  simp [hZ]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hx : z=x
  · subst z; simp [edgeWeight,parityGraphOutside_loop]
  · by_cases hy : z=y
    · subst z; simp [edgeWeight,parityGraphOutside_loop]
    · simp [hx,hy]

theorem rowCrossPayoff_rewrite_graph {X : Type*} [Fintype X] [DecidableEq X]
    (A B : X → X → Bool) (r q : Bool → X → Bool)
    (hA : ∀ x y,A x y=A y x) (hAl : ∀ x,A x x=false)
    (hB : ∀ x y,B x y=B y x) (hBl : ∀ x,B x x=false)
    (F W : X×X → ℝ) (hAB : A=B) (hr : r=q) (hW : F=W) :
    rowCrossPayoff (literalRowComponent A r hA hAl) F r =
      rowCrossPayoff (literalRowComponent B q hB hBl) W q := by
  subst B q W
  rfl

theorem virtualPair_actual_canonical_score {k : ℕ} (G : StaticParityGraphType V k)
    {u v : V⊕Bool} (hUV : u≠v) :
    rootCrossColor G.1 (physicalColorCenter G.1) u v (staticActualComp G u v)=
      canonicalCrossPayoff (rootPairRelabel G v u) := by
  let e := pairCanonicalExteriorEmbedding u v
  let E := staticRootPerm v u
  let H := rootPairRelabel G v u
  rw [show staticActualComp G u v=physicalXorComp G.1 u v G.2.1 G.2.2.1 from rfl,
    projected_rootCrossColor_exact G.1 u v e G.2.1 G.2.2.1
      (pairCanonicalExteriorEmbedding_excludes hUV) (pairCanonicalExteriorEmbedding_covers_tips G.1 hUV)]
  unfold canonicalCrossPayoff
  dsimp only
  have he := projectedCanonicalRows_exact G hUV
  apply rowCrossPayoff_rewrite_graph _ _ _ _ _ _ _ _ _ _ he.1 he.2
  funext xy
  unfold tipPairWeight reducedSamplePairWeight
  rw [show physicalColorCenter H.1=physicalColorCenter G.1 from
    staticColorCenter_same_M H G (staticGraphEdgeCount_relabel E G)]
  congr 1
  rw [←canonical_exteriorCodegree_reduced H]
  have hu : E.symm (Sum.inr false)=u := E.symm_apply_eq.mpr (staticRootPerm_second v u).symm
  have hv : E.symm (Sum.inr true)=v := E.symm_apply_eq.mpr (staticRootPerm_first hUV.symm).symm
  have hx := exteriorCodegree_reindex_bool E.symm G.1 (Sum.inr false) (Sum.inr true)
    (Sum.inl xy.1) (Sum.inl xy.2)
  rw [hu,hv] at hx
  exact hx.symm

theorem virtualPair_canonical_geometry {k : ℕ} (G : StaticParityGraphType V k)
    {u v : V⊕Bool} (hUV : u≠v) (M χ : ℝ) (hM : 0≤M)
    (hSize : ∀ j,restrictedComponentSize (xorRowsSupport (canonicalColourRows (rootPairRelabel G v u).1))
      (literalRowComponent (parityGraphOutside (rootPairRelabel G v u))
        (canonicalColourRows (rootPairRelabel G v u).1)
        (parityGraphOutside_sym (rootPairRelabel G v u)) (parityGraphOutside_loop (rootPairRelabel G v u))) j≤M)
    (hSus : restrictedComponentSquareMass (xorRowsSupport (canonicalColourRows (rootPairRelabel G v u).1))
      (literalRowComponent (parityGraphOutside (rootPairRelabel G v u))
        (canonicalColourRows (rootPairRelabel G v u).1)
        (parityGraphOutside_sym (rootPairRelabel G v u)) (parityGraphOutside_loop (rootPairRelabel G v u)))≤χ) :
    (∀ j,restrictedComponentSize (physicalTipSupport G.1 u v) (physicalXorComp G.1 u v G.2.1 G.2.2.1) j≤M) ∧
      restrictedComponentSquareMass (physicalTipSupport G.1 u v) (physicalXorComp G.1 u v G.2.1 G.2.2.1)≤χ := by
  let e := pairCanonicalExteriorEmbedding u v
  let A := projectedPairExterior G.1 e
  let r := projectedPairRows G.1 u v e
  let H := rootPairRelabel G v u
  have he := projectedCanonicalRows_exact G hUV
  have heC : literalRowComponent A r (fun x y=>G.2.1 (e x) (e y)) (fun x=>G.2.2.1 (e x)) =
      literalRowComponent (parityGraphOutside H) (canonicalColourRows H.1)
        (parityGraphOutside_sym H) (parityGraphOutside_loop H) := by
    have ho (B : V → V → Bool) (q : Bool → V → Bool)
        (hs : ∀ x y,B x y=B y x) (hl : ∀ x,B x x=false)
        (hB : B=parityGraphOutside H) (hr : q=canonicalColourRows H.1) :
        literalRowComponent B q hs hl = literalRowComponent (parityGraphOutside H) (canonicalColourRows H.1)
          (parityGraphOutside_sym H) (parityGraphOutside_loop H) := by subst B q; rfl
    exact ho _ _ _ _ he.1 he.2
  have heR : xorRowsSupport r=xorRowsSupport (canonicalColourRows H.1) := congrArg xorRowsSupport he.2
  constructor
  · intro j
    apply projectedPair_cap_to_full G.1 u v e G.2.1 G.2.2.1
      (pairCanonicalExteriorEmbedding_excludes hUV) (pairCanonicalExteriorEmbedding_covers_tips G.1 hUV) M hM _ j
    intro a
    change restrictedComponentSize (xorRowsSupport r) (literalRowComponent A r _ _) a≤M
    rw [heR,heC]
    exact hSize _
  · rw [←projectedPair_susceptibility G.1 u v e G.2.1 G.2.2.1
      (pairCanonicalExteriorEmbedding_excludes hUV) (pairCanonicalExteriorEmbedding_covers_tips G.1 hUV)]
    change restrictedComponentSquareMass (xorRowsSupport r) (literalRowComponent A r _ _)≤χ
    rw [heR,heC]
    exact hSus

end JSP960.BookPrivateCavity.SameM

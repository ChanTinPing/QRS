module


public import BookPrivateCavitySameMStaticObservedCrossRate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir
variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

omit [DecidableEq U] in
theorem physicalXorGraph_swap (A : U→U→Bool) (u v : U)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) :
    physicalXorGraph A u v hs hl=physicalXorGraph A v u hs hl := by
  ext x y
  change y ∈ xorNeighborhood A u v x ↔ y ∈ xorNeighborhood A v u x
  simp only [xor_neighborhood_mem,xorTip]
  aesop

omit [DecidableEq U] in
theorem physicalTipSupport_swap (A : U→U→Bool) (u v : U) :
    physicalTipSupport A u v=physicalTipSupport A v u := by
  classical
  ext x
  simp [physicalTipSupport,xorTip]
  aesop

theorem canonical_susceptibility_eq_physical {k : ℕ} (G : StaticParityGraphType V k)
    {u v : V⊕Bool} (hUV : u≠v) :
    trueRowSusceptibility (rootPairRelabel G v u)=
      restrictedComponentSquareMass (physicalTipSupport G.1 u v) (physicalXorComp G.1 u v G.2.1 G.2.2.1) := by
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
  rw [←projectedPair_susceptibility G.1 u v e G.2.1 G.2.2.1
    (pairCanonicalExteriorEmbedding_excludes hUV) (pairCanonicalExteriorEmbedding_covers_tips G.1 hUV)]
  change _=restrictedComponentSquareMass (xorRowsSupport r) (literalRowComponent A r _ _)
  rw [congrArg xorRowsSupport he.2,heC,canonicalColour_exclusive_support,canonicalColour_component_literal]
  rfl

theorem canonical_susceptibility_swap {k : ℕ} (G : StaticParityGraphType V k)
    {u v : V⊕Bool} (hUV : u≠v) :
    trueRowSusceptibility (rootPairRelabel G u v)=trueRowSusceptibility (rootPairRelabel G v u) := by
  rw [canonical_susceptibility_eq_physical G hUV, canonical_susceptibility_eq_physical G hUV.symm]
  rw [physicalTipSupport_swap G.1 u v]
  unfold physicalXorComp
  rw [physicalXorGraph_swap G.1 u v G.2.1 G.2.2.1]

theorem actualGoodGeometry_all_ordered_sus {k : ℕ} (G : StaticParityGraphType V k)
    (hg : actualStaticGoodGeometry G=true) {u v : V⊕Bool} (hUV : u≠v) :
    trueRowSusceptibility (rootPairRelabel G v u) ≤ staticSusceptibilityThreshold (Fintype.card V) := by
  classical
  have hbad : actualAnyRootLargeSus G=false := by
    have hh : actualAnyRootLongPath (logForestCut (Fintype.card V)+1) G=false ∧ actualAnyRootLargeSus G=false := by
      simpa [actualStaticGoodGeometry] using (Bool.and_eq_true_iff.mp hg).2
    exact hh.2
  have hnone := of_decide_eq_false hbad
  let e := Sym2.mk v u
  have hm : e∈(allOffDiagonal : Finset (Sym2 (V⊕Bool))) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hh=>hUV.symm (Sym2.mk_isDiag_iff.mp hh)⟩
  have hh := (Sym2.mk_eq_mk_iff (p := (physicalU e,physicalV e)) (q := (v,u))).mp (physicalEndpoints_spec e)
  have hlt : trueRowSusceptibility (rootPairRelabel G (physicalU e) (physicalV e)) <
      staticSusceptibilityThreshold (Fintype.card V) := lt_of_not_ge (fun h=>hnone ⟨e,hm,h⟩)
  rcases hh with h|h
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change physicalU e=v at h1
    change physicalV e=u at h2
    simpa only [h1,h2] using hlt.le
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    rw [←canonical_susceptibility_swap G hUV]
    change physicalU e=u at h1
    change physicalV e=v at h2
    simpa only [h1,h2] using hlt.le
theorem staticCrossTotal_visible_rate {k : ℕ} (hk : k<2)
    (n : ℝ) (hn : 2≤n) (hn₂ : 2≤n^(1/16:ℝ)) (hCard : n=(Fintype.card V:ℝ))
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hTot : ∑ G,P G≤1)
    (kept : StaticParityGraphType V k→Bool)
    (hGood : ∀ G,kept G=true→actualStaticGoodGeometry G=true)
    (hCode : ∀ G,kept G=true→∀ u v : V⊕Bool,u≠v→
      (∑ z,(if G.1 u z then (1:ℝ) else 0)*(if G.1 v z then 1 else 0))≤n^(1/128:ℝ))
    (hBig : ∀ G,kept G=true→staticAnyLargeComponent (n^(1/64:ℝ)) G=false) :
    staticCommonGatedMoment P kept (fun G=>|physicalCrossTotal G.1 (physicalColorCenter G.1) (staticActualComp G)|)/(n^2*Real.sqrt n) ≤116*n^(-1/64:ℝ) := by
  classical
  refine staticCrossTotal_geometry_rate hk n hn hn₂ hCard P hP hTot kept ?_ hCode hBig ?_
  · intro G hg
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (hGood G hg)).1
  · intro G hg u v huv
    rw [hCard]
    exact actualGoodGeometry_all_ordered_sus G (hGood G hg) huv

end JSP960.BookPrivateCavity.SameM


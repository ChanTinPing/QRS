module

public import BookPrivateCavitySameMStaticObservedCanonicalRow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir
variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem reflTransGen_embedding_iff (e : V↪U) (p : V → V → Prop) (q : U → U → Prop)
    (hMap : ∀ x y,p x y ↔ q (e x) (e y))
    (hCov : ∀ x y,q x y → y∈Set.range e) (x y : V) :
    Relation.ReflTransGen p x y ↔ Relation.ReflTransGen q (e x) (e y) := by
  constructor
  · intro h
    exact h.lift e (fun a b=> (hMap a b).mp)
  · intro h
    have lift (z : U) (h : Relation.ReflTransGen q (e x) z) :
        ∃ a,e a=z ∧ Relation.ReflTransGen p x a := by
      induction h with
      | refl => exact ⟨x,rfl,.refl⟩
      | @tail z₁ z₂ _ hQ ih =>
        obtain ⟨a,ha,hA⟩ := ih
        obtain ⟨b,hb⟩ := hCov _ _ hQ
        exact ⟨b,hb,.tail hA ((hMap a b).mpr (ha.symm ▸ hb.symm ▸ hQ))⟩
    obtain ⟨a,ha,hA⟩ := lift (e y) h
    exact e.injective ha ▸ hA

def projectedPairRows (A : U → U → Bool) (u v : U) (e : V↪U) (b : Bool) (x : V) : Bool :=
  A (if b then v else u) (e x)

def projectedPairExterior (A : U → U → Bool) (e : V↪U) (x y : V) : Bool := A (e x) (e y)

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem projected_tip_iff (A : U → U → Bool) (u v : U) (e : V↪U)
    (he : ∀ x,e x≠u ∧ e x≠v) (x : V) :
    projectedPairRows A u v e false x≠projectedPairRows A u v e true x ↔ xorTip A u v (e x) := by
  simp [projectedPairRows,xorTip,he x]

omit [DecidableEq U] [DecidableEq V] in
theorem projectedPairComponent_iff (A : U → U → Bool) (u v : U) (e : V↪U)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (he : ∀ x,e x≠u ∧ e x≠v) (hCov : ∀ z,xorTip A u v z → z∈Set.range e) (x y : V) :
    literalRowComponent (projectedPairExterior A e) (projectedPairRows A u v e)
      (fun x y=>hs (e x) (e y)) (fun x=>hl (e x)) x =
    literalRowComponent (projectedPairExterior A e) (projectedPairRows A u v e)
      (fun x y=>hs (e x) (e y)) (fun x=>hl (e x)) y ↔
    physicalXorComp A u v hs hl (e x)=physicalXorComp A u v hs hl (e y) := by
  erw [literalRowComponent_iff,physicalXorComp_iff,SimpleGraph.reachable_iff_reflTransGen]
  apply reflTransGen_embedding_iff e
  · intro a b
    change exclusiveEdge (projectedPairExterior A e) (projectedPairRows A u v e false)
      (projectedPairRows A u v e true) a b ↔ e b∈xorNeighborhood A u v (e a)
    rw [xor_neighborhood_mem]
    unfold exclusiveEdge projectedPairExterior
    rw [projected_tip_iff A u v e he,projected_tip_iff A u v e he]
    tauto
  · intro a b h
    exact hCov b ((xor_neighborhood_mem A u v a b).mp h).2.1

theorem projected_rootCrossColor_exact (A : U → U → Bool) (u v : U) (e : V↪U)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (he : ∀ x,e x≠u ∧ e x≠v) (hCov : ∀ z,xorTip A u v z → z∈Set.range e) (m : ℝ) :
    rootCrossColor A m u v (physicalXorComp A u v hs hl) =
      rowCrossPayoff (literalRowComponent (projectedPairExterior A e) (projectedPairRows A u v e)
          (fun x y=>hs (e x) (e y)) (fun x=>hl (e x)))
        (fun xy=>tipPairWeight A m u v (e xy.1) (e xy.2)) (projectedPairRows A u v e) := by
  classical
  let c := physicalXorComp A u v hs hl
  let C := literalRowComponent (projectedPairExterior A e) (projectedPairRows A u v e)
          (fun x y=>hs (e x) (e y)) (fun x=>hl (e x))
  let R := xorRowsSupport (projectedPairRows A u v e)
  let ep : V×V↪U×U := ⟨fun p=>(e p.1,e p.2),fun p q h=>Prod.ext (e.injective (congrArg Prod.fst h))
    (e.injective (congrArg Prod.snd h))⟩
  have hR (x : V) : x∈R ↔ xorTip A u v (e x) := by
    unfold R xorRowsSupport
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact projected_tip_iff A u v e he x
  have hF : ((crossTerms C).filter (fun xy=>xy.1∈R ∧ xy.2∈R)).map ep=crossTipPairs A u v c := by
    ext xy
    constructor
    · intro hxy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hxy
      have h' := Finset.mem_filter.mp hp
      have hn := (Finset.mem_filter.mp h'.1).2
      have hx := (hR _).mp h'.2.1
      have hy := (hR _).mp h'.2.2
      have hC : c (ep p).1≠c (ep p).2 := fun hZ=>hn
        ((projectedPairComponent_iff A u v e hs hl he hCov _ _).mpr hZ)
      have huv : u≠v := fun huv=>hx.2.2 (congrArg (fun z=>A z (e p.1)) huv)
      have hxy : (ep p).1≠(ep p).2 := fun h=>hC (congrArg c h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨huv,hx.1.symm,hy.1.symm,hx.2.1.symm,hy.2.1.symm,hxy⟩,hx,hy,hC⟩
    · intro hxy
      obtain ⟨_,_,hx,hy,hn⟩ := Finset.mem_filter.mp hxy
      obtain ⟨x,hx'⟩ := hCov _ hx
      obtain ⟨y,hy'⟩ := hCov _ hy
      refine Finset.mem_map.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,?_⟩,(hR x).mpr (hx'.symm ▸ hx),(hR y).mpr (hy'.symm ▸ hy)⟩,Prod.ext hx' hy'⟩
      exact fun hZ=>hn (hx' ▸ hy' ▸ (projectedPairComponent_iff A u v e hs hl he hCov x y).mp hZ)
  have hsSign (x : V) : rowSign (projectedPairRows A u v e) x=tipSign A u v (e x) := by
    simp [rowSign,tipSign,edgeWeight,projectedPairRows]
  unfold rootCrossColor rowCrossPayoff
  rw [←hF,Finset.sum_map]
  symm
  trans ∑ p∈(crossTerms C).filter (fun xy=>xy.1∈R ∧ xy.2∈R),
      tipPairWeight A m u v (e p.1) (e p.2) *
        rowSign (projectedPairRows A u v e) p.1 * rowSign (projectedPairRows A u v e) p.2
  · symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro xy hC hN
    have h' : ¬ (xy.1∈R ∧ xy.2∈R) := fun he=>hN (Finset.mem_filter.mpr ⟨hC,he⟩)
    by_cases h₁ : xy.1∈R
    · have h₂ : xy.2∉R := fun h₂=>h' ⟨h₁,h₂⟩
      have h₂' : projectedPairRows A u v e false xy.2=projectedPairRows A u v e true xy.2 := by
        by_cases hz : projectedPairRows A u v e false xy.2=projectedPairRows A u v e true xy.2
        · exact hz
        · exact False.elim (h₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))
      simp [rowSign,h₂']
    · have h₁' : projectedPairRows A u v e false xy.1=projectedPairRows A u v e true xy.1 := by
        by_cases hz : projectedPairRows A u v e false xy.1=projectedPairRows A u v e true xy.1
        · exact hz
        · exact False.elim (h₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))
      simp [rowSign,h₁']
  · apply Finset.sum_congr rfl
    intro xy _
    unfold globalTipWeight
    rw [hsSign,hsSign]
    change _ = tipSign A u v (e xy.1)*tipSign A u v (e xy.2)*tipPairWeight A m u v (e xy.1) (e xy.2)
    ring

noncomputable def physicalTipSupport (A : U → U → Bool) (u v : U) : Finset U := by
  classical exact Finset.univ.filter (xorTip A u v)

omit [DecidableEq U] [DecidableEq V] in
theorem projectedPair_support_map (A : U → U → Bool) (u v : U) (e : V↪U)
    (he : ∀ x,e x≠u ∧ e x≠v) (hCov : ∀ z,xorTip A u v z → z∈Set.range e) :
    (xorRowsSupport (projectedPairRows A u v e)).map e=physicalTipSupport A u v := by
  classical
  ext z
  simp only [physicalTipSupport,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (projected_tip_iff A u v e he _).mp (Finset.mem_filter.mp hx).2
  · intro hz
    obtain ⟨x,hx⟩ := hCov z hz
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(projected_tip_iff A u v e he x).mpr
      (hx.symm ▸ hz)⟩,hx⟩

theorem projectedPair_component_size (A : U → U → Bool) (u v : U) (e : V↪U)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (he : ∀ x,e x≠u ∧ e x≠v) (hCov : ∀ z,xorTip A u v z → z∈Set.range e) (x : V) :
    let C := literalRowComponent (projectedPairExterior A e) (projectedPairRows A u v e)
      (fun x y=>hs (e x) (e y)) (fun x=>hl (e x))
    let c := physicalXorComp A u v hs hl
    restrictedComponentSize (xorRowsSupport (projectedPairRows A u v e)) C (C x)=
      restrictedComponentSize (physicalTipSupport A u v) c (c (e x)) := by
  dsimp only
  let C := literalRowComponent (projectedPairExterior A e) (projectedPairRows A u v e)
      (fun x y=>hs (e x) (e y)) (fun x=>hl (e x))
  let c := physicalXorComp A u v hs hl
  let R := xorRowsSupport (projectedPairRows A u v e)
  have hf : (R.filter (fun y=>C y=C x)).map e=
      (physicalTipSupport A u v).filter (fun y=>c y=c (e x)) := by
    ext z
    simp only [Finset.mem_map,Finset.mem_filter,←projectedPair_support_map A u v e he hCov]
    constructor
    · rintro ⟨a,⟨ha,hp⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,(projectedPairComponent_iff A u v e hs hl he hCov _ _).mp hp⟩
    · rintro ⟨⟨a,ha,rfl⟩,hp⟩
      exact ⟨a,⟨ha,(projectedPairComponent_iff A u v e hs hl he hCov _ _).mpr hp⟩,rfl⟩
  unfold restrictedComponentSize
  change ((R.filter (fun y=>C y=C x)).card:ℝ)=_
  rw [←hf,Finset.card_map]

theorem projectedPair_susceptibility (A : U → U → Bool) (u v : U) (e : V↪U)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (he : ∀ x,e x≠u ∧ e x≠v) (hCov : ∀ z,xorTip A u v z → z∈Set.range e) :
    let C := literalRowComponent (projectedPairExterior A e) (projectedPairRows A u v e)
      (fun x y=>hs (e x) (e y)) (fun x=>hl (e x))
    let c := physicalXorComp A u v hs hl
    restrictedComponentSquareMass (xorRowsSupport (projectedPairRows A u v e)) C=
      restrictedComponentSquareMass (physicalTipSupport A u v) c := by
  dsimp only
  let C := literalRowComponent (projectedPairExterior A e) (projectedPairRows A u v e)
      (fun x y=>hs (e x) (e y)) (fun x=>hl (e x))
  let c := physicalXorComp A u v hs hl
  let R := xorRowsSupport (projectedPairRows A u v e)
  let ep : V×V↪U×U := ⟨fun p=>(e p.1,e p.2),fun p q h=>Prod.ext (e.injective (congrArg Prod.fst h))
    (e.injective (congrArg Prod.snd h))⟩
  have hf : (connectedMarkedPairs R C).map ep=connectedMarkedPairs (physicalTipSupport A u v) c := by
    ext z
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨hS,hC⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,
        (projectedPairComponent_iff A u v e hs hl he hCov _ _).mp hC⟩
      · rw [←projectedPair_support_map A u v e he hCov]; exact Finset.mem_map.mpr ⟨p.1,hx,rfl⟩
      · rw [←projectedPair_support_map A u v e he hCov]; exact Finset.mem_map.mpr ⟨p.2,hy,rfl⟩
    · intro h
      obtain ⟨hS,hC⟩ := Finset.mem_filter.mp h
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hS
      rw [←projectedPair_support_map A u v e he hCov] at hx hy
      obtain ⟨x,hx,heX⟩ := Finset.mem_map.mp hx
      obtain ⟨y,hy,heY⟩ := Finset.mem_map.mp hy
      refine Finset.mem_map.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,?_⟩,Prod.ext heX heY⟩
      exact (projectedPairComponent_iff A u v e hs hl he hCov x y).mpr (heX.symm ▸ heY.symm ▸ hC)
  change restrictedComponentSquareMass R C=restrictedComponentSquareMass (physicalTipSupport A u v) c
  rw [←connectedMarkedPairs_card_eq,←connectedMarkedPairs_card_eq,←hf,Finset.card_map]

theorem projectedPair_cap_from_full (A : U → U → Bool) (u v : U) (e : V↪U)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (he : ∀ x,e x≠u ∧ e x≠v) (hCov : ∀ z,xorTip A u v z → z∈Set.range e)
    (M : ℝ) (hM : 0≤M)
    (hCap : ∀ j,restrictedComponentSize (physicalTipSupport A u v) (physicalXorComp A u v hs hl) j≤M)
    (j : V) :
    restrictedComponentSize (xorRowsSupport (projectedPairRows A u v e))
      (literalRowComponent (projectedPairExterior A e) (projectedPairRows A u v e)
        (fun x y=>hs (e x) (e y)) (fun x=>hl (e x))) j≤M := by
  classical
  let C := literalRowComponent (projectedPairExterior A e) (projectedPairRows A u v e)
      (fun x y=>hs (e x) (e y)) (fun x=>hl (e x))
  let R := xorRowsSupport (projectedPairRows A u v e)
  by_cases hF : (R.filter (fun x=>C x=j)).Nonempty
  · obtain ⟨x,hx⟩ := hF
    have he' := (Finset.mem_filter.mp hx).2
    change restrictedComponentSize R C j≤M
    rw [←he',projectedPair_component_size A u v e hs hl he hCov]
    exact hCap _
  · have he' := Finset.not_nonempty_iff_eq_empty.mp hF
    change ((R.filter (fun x=>C x=j)).card:ℝ)≤M
    simpa [he'] using hM

theorem projectedPair_cap_to_full (A : U → U → Bool) (u v : U) (e : V↪U)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (he : ∀ x,e x≠u ∧ e x≠v) (hCov : ∀ z,xorTip A u v z → z∈Set.range e)
    (M : ℝ) (hM : 0≤M)
    (hCap : ∀ j,restrictedComponentSize (xorRowsSupport (projectedPairRows A u v e))
      (literalRowComponent (projectedPairExterior A e) (projectedPairRows A u v e)
        (fun x y=>hs (e x) (e y)) (fun x=>hl (e x))) j≤M) (j : U) :
    restrictedComponentSize (physicalTipSupport A u v) (physicalXorComp A u v hs hl) j≤M := by
  classical
  let c := physicalXorComp A u v hs hl
  let R := physicalTipSupport A u v
  by_cases hF : (R.filter (fun x=>c x=j)).Nonempty
  · obtain ⟨x,hx⟩ := hF
    have he' := (Finset.mem_filter.mp hx).2
    obtain ⟨a,ha⟩ := hCov x ((Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)
    change restrictedComponentSize R c j≤M
    rw [←he',←ha,←projectedPair_component_size A u v e hs hl he hCov]
    exact hCap _
  · have he' := Finset.not_nonempty_iff_eq_empty.mp hF
    change ((R.filter (fun x=>c x=j)).card:ℝ)≤M
    simpa [he'] using hM

end JSP960.BookPrivateCavity.SameM

module

public import BookPrivateCavitySameMReservoirParitySwitchCount
public import BookPrivateCavitySameMPositivePinPlacebo
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev RowState (V : Type*) := Finset V × Finset V

noncomputable def frozenNeighborhood (F : Finset (Sym2 V)) (x : V) : Finset V :=
  Finset.univ.filter (fun y => Sym2.mk x y∈F)

def addPlacebo (p : Option V) (I : Finset V) : Finset V :=
  p.elim I (fun z => insert z I)

noncomputable def rowSwitchOpts (F : Finset (Sym2 V)) (uv : Bool) (J I T : Finset V) : Finset (Option V) :=
  if J.card%2=1 then ((JSP960.BookPrivateCavity.SameM.placeboOpts (frozenNeighborhood F)
    I (if uv then T else ∅) J).image some)
  else {none}

noncomputable def rowSwitchPairs (F : Finset (Sym2 V)) (uv : Bool)
    (J X : RowState V) : Finset (Option V × Option V) :=
  ((rowSwitchOpts F uv J.1 X.1 X.2) ×ˢ (rowSwitchOpts F uv J.2 X.2 X.1)).filter
    (fun pq => pq.1=none ∨ pq.2=none ∨ pq.1≠pq.2)

def rowSwitchOutput (J X : RowState V) (pq : Option V × Option V) : RowState V :=
  (addPlacebo pq.1 (X.1\J.1),addPlacebo pq.2 (X.2\J.2))

def rowSwitchAdded (J : RowState V) : ℕ := J.1.card%2+J.2.card%2

def placeboPresent (p : Option V) : ℕ := p.elim 0 (fun _=>1)

theorem rowSwitchOpts_card_presence (F : Finset (Sym2 V)) (uv : Bool) (J I T : Finset V)
    (p : Option V) (hp : p∈rowSwitchOpts F uv J I T) :
    placeboPresent p=J.card%2 ∧ ∀ z : V,p=some z →
      z∉I ∧ z∉(if uv then T else ∅) ∧ (∀ y∈I,Sym2.mk y z∉F) := by
  unfold rowSwitchOpts at hp
  by_cases hJ : J.card%2=1
  · rw [ite_eq_left hJ] at hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    have hZ := (JSP960.BookPrivateCavity.SameM.placebo_mem (frozenNeighborhood F) I
        (if uv then T else ∅) J z).mp hz
    refine ⟨hJ.symm,?_⟩
    intro x hx
    cases hx
    exact ⟨hZ.2.1,hZ.2.2.1,fun y hy hn => hZ.1 y hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)⟩
  · rw [ite_eq_right hJ] at hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact ⟨by change 0=J.card%2; omega,fun _ h => nomatch h⟩

omit [Fintype V] in
theorem addPlacebo_subset_switch (p : Option V) (I J : Finset V) :
    addPlacebo p (I\J) ⊆ (p.elim I (fun z => insert z I)) := by
  cases p
  · exact Finset.sdiff_subset
  · intro v hv
    exact (Finset.mem_insert.mp hv).elim (fun h => Finset.mem_insert.mpr (Or.inl h))
      (fun h => Finset.mem_insert_of_mem (Finset.mem_sdiff.mp h).1)

omit [Fintype V] in
theorem addPlacebo_card_switch (p : Option V) (I J : Finset V)
    (hJ : J⊆I) (hp : ∀ z,p=some z→z∉I) :
    (addPlacebo p (I\J)).card=I.card-J.card+placeboPresent p := by
  have hc : (I\J).card=I.card-J.card := by have h := Finset.card_sdiff_add_card_eq_card hJ; omega
  cases p with
  | none => simpa [addPlacebo,placeboPresent] using hc
  | some z =>
    have h := hp z rfl
    simp [addPlacebo,placeboPresent,Finset.card_insert_of_notMem (fun hh => h (Finset.mem_sdiff.mp hh).1),hc]

theorem rowSwitchOutput_size_parity (F : Finset (Sym2 V)) (uv : Bool) (J X : RowState V)
    (pq : Option V × Option V) (hJ₁ : J.1⊆X.1) (hJ₂ : J.2⊆X.2) (hP : pq∈rowSwitchPairs F uv J X) :
    let Y := rowSwitchOutput J X pq
    Y.1.card≤X.1.card ∧ Y.2.card≤X.2.card ∧
    Y.1.card%2=X.1.card%2 ∧ Y.2.card%2=X.2.card%2 ∧
    Y.1.card+Y.2.card+(J.1.card+J.2.card-rowSwitchAdded J)=X.1.card+X.2.card := by
  dsimp only
  obtain ⟨hM,_⟩ := Finset.mem_filter.mp hP
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hM
  obtain ⟨h1p,h1f⟩ := rowSwitchOpts_card_presence F uv J.1 X.1 X.2 pq.1 h₁
  obtain ⟨h2p,h2f⟩ := rowSwitchOpts_card_presence F uv J.2 X.2 X.1 pq.2 h₂
  have hC₁ := addPlacebo_card_switch pq.1 X.1 J.1 hJ₁ (fun z hz=>(h1f z hz).1)
  have hC₂ := addPlacebo_card_switch pq.2 X.2 J.2 hJ₂ (fun z hz=>(h2f z hz).1)
  have hs₁ := Finset.card_le_card hJ₁
  have hs₂ := Finset.card_le_card hJ₂
  have hA₁ : J.1.card%2 ≤ J.1.card := Nat.mod_le _ _
  have hA₂ : J.2.card%2 ≤ J.2.card := Nat.mod_le _ _
  simp only [rowSwitchOutput,rowSwitchAdded,hC₁,hC₂,h1p,h2p]
  omega

omit [Fintype V] in
theorem good_placebo_preserves_row (F : Finset (Sym2 V)) (I J : Finset V) (p : Option V)
    (hF : Disjoint F (rowForbidden I))
    (hp : ∀ z,p=some z → z∉I ∧ ∀ y∈I,Sym2.mk y z∉F) :
    Disjoint F (rowForbidden (addPlacebo p (I\J))) := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  refine Sym2.inductionOn e (fun x y he he' => ?_) he he'
  obtain ⟨hx,hy,hne⟩ := (rowForbidden_mk _ x y).mp he'
  cases p with
  | none =>
    exact Finset.disjoint_left.mp hF he ((rowForbidden_mk _ _ _).mpr
      ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1,hne⟩)
  | some z =>
    have hz := hp z rfl
    change x∈insert z (I\J) at hx
    change y∈insert z (I\J) at hy
    rcases Finset.mem_insert.mp hx with hhx|hhx <;> rcases Finset.mem_insert.mp hy with hhy|hhy
    · exact hne (hhx.trans hhy.symm)
    · apply hz.2 y (Finset.mem_sdiff.mp hhy).1
      rw [Sym2.eq_swap (a := y) (b := z),←hhx]
      exact he
    · apply hz.2 x (Finset.mem_sdiff.mp hhx).1
      rwa [←hhy]
    · exact Finset.disjoint_left.mp hF he ((rowForbidden_mk _ _ _).mpr
        ⟨(Finset.mem_sdiff.mp hhx).1,(Finset.mem_sdiff.mp hhy).1,hne⟩)

theorem rowSwitchOutput_good (F : Finset (Sym2 V)) (uv : Bool) (J X : RowState V)
    (pq : Option V × Option V) (hX : twoRowsOkay F X.1 X.2 uv)
    (hp : pq∈rowSwitchPairs F uv J X) :
    let Y := rowSwitchOutput J X pq
    twoRowsOkay F Y.1 Y.2 uv := by
  dsimp only
  obtain ⟨hP,hDistinct⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hP
  obtain ⟨_,h1f⟩ := rowSwitchOpts_card_presence F uv J.1 X.1 X.2 pq.1 h₁
  obtain ⟨_,h2f⟩ := rowSwitchOpts_card_presence F uv J.2 X.2 X.1 pq.2 h₂
  have hF₁ : Disjoint F (rowForbidden X.1) := hX.1.mono Finset.Subset.rfl Finset.subset_union_left
  have hF₂ : Disjoint F (rowForbidden X.2) := hX.1.mono Finset.Subset.rfl Finset.subset_union_right
  have hU := good_placebo_preserves_row F X.1 J.1 pq.1 hF₁ (fun z hz => ⟨(h1f z hz).1,(h1f z hz).2.2⟩)
  have hV := good_placebo_preserves_row F X.2 J.2 pq.2 hF₂ (fun z hz => ⟨(h2f z hz).1,(h2f z hz).2.2⟩)
  refine ⟨Finset.disjoint_union_right.mpr ⟨hU,hV⟩,?_⟩
  intro huv
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have hd := Finset.disjoint_left.mp (hX.2 huv)
  change z∈addPlacebo pq.1 (X.1\J.1) at hz
  change z∈addPlacebo pq.2 (X.2\J.2) at hz'
  have hFst : z∈X.1 ∨ pq.1=some z := by
    cases h : pq.1 <;> simp_all [addPlacebo,Finset.mem_sdiff,Finset.mem_insert,eq_comm]
    exact hz.elim Or.inr (fun h => Or.inl h.1)

  have hSnd : z∈X.2 ∨ pq.2=some z := by
    cases h : pq.2 <;> simp_all [addPlacebo,Finset.mem_sdiff,Finset.mem_insert,eq_comm]
    exact hz'.elim Or.inr (fun h => Or.inl h.1)

  rcases hFst with h|h <;> rcases hSnd with h'|h'
  · exact hd h h'
  · exact (by simpa [huv] using (h2f z h').2.1 : z∉X.1) h
  · exact (by simpa [huv] using (h1f z h).2.1 : z∉X.2) h'
  · simp [h,h'] at hDistinct

end JSP960.BookPrivateCavity.SameM.Reservoir


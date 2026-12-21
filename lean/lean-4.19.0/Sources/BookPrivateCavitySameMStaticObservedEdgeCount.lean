module

public import BookPrivateCavitySameMStaticObservedMaskExact
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def encodedExteriorEdge (e : Sym2 V) : Sym2 (V⊕Bool) := e.map Sum.inl
def encodedSpoke (b : Bool) (x : V) : Sym2 (V⊕Bool) := Sym2.mk (Sum.inl x,Sum.inr b)
def encodedRootEdge : Sym2 (V⊕Bool) := Sym2.mk (Sum.inr false,Sum.inr true)

omit [Fintype V] [DecidableEq V] in
theorem encodedExteriorEdge_injective : Function.Injective (encodedExteriorEdge (V:=V)) := by
  intro e e' h
  refine Sym2.inductionOn e (fun a b h => ?_) h
  refine Sym2.inductionOn e' (fun c d h => ?_) h
  rcases Sym2.mk_eq_mk_iff.mp h with hh|hh
  · exact Sym2.mk_eq_mk_iff.mpr (Or.inl (Prod.ext (Sum.inl.inj (congrArg Prod.fst hh)) (Sum.inl.inj (congrArg Prod.snd hh))))
  · exact Sym2.mk_eq_mk_iff.mpr (Or.inr (Prod.ext (Sum.inl.inj (congrArg Prod.fst hh)) (Sum.inl.inj (congrArg Prod.snd hh))))

omit [Fintype V] [DecidableEq V] in
theorem encodedSpoke_injective (b : Bool) : Function.Injective (encodedSpoke (V:=V) b) := by
  intro x y h
  rcases Sym2.mk_eq_mk_iff.mp h with hh|hh
  · exact Sum.inl.inj (congrArg Prod.fst hh)
  · exact Sum.noConfusion (congrArg Prod.fst hh)

omit [Fintype V] [DecidableEq V] in
theorem encodedExterior_ne_spoke (e : Sym2 V) (b : Bool) (x : V) :
    encodedExteriorEdge e≠encodedSpoke b x := by
  refine Sym2.inductionOn e ?_
  intro z w h
  rcases Sym2.mk_eq_mk_iff.mp h with hh|hh
  · exact Sum.noConfusion (congrArg Prod.snd hh)
  · exact Sum.noConfusion (congrArg Prod.fst hh)

omit [Fintype V] [DecidableEq V] in
theorem encodedExterior_ne_bridge (e : Sym2 V) : encodedExteriorEdge e≠(encodedRootEdge : Sym2 (V⊕Bool)) := by
  refine Sym2.inductionOn e ?_
  intro z w h
  rcases Sym2.mk_eq_mk_iff.mp h with hh|hh <;> exact Sum.noConfusion (congrArg Prod.fst hh)

omit [Fintype V] [DecidableEq V] in
theorem encodedSpoke_ne_bridge (b : Bool) (x : V) : encodedSpoke b x≠encodedRootEdge := by
  intro h
  rcases Sym2.mk_eq_mk_iff.mp h with hh|hh <;> exact Sum.noConfusion (congrArg Prod.fst hh)

omit [Fintype V] [DecidableEq V] in
theorem encodedSpoke_true_ne_false (x y : V) : encodedSpoke true x≠encodedSpoke false y := by
  intro h
  rcases Sym2.mk_eq_mk_iff.mp h with hh|hh
  · exact Bool.noConfusion (Sum.inr.inj (congrArg Prod.snd hh))
  · exact Sum.noConfusion (congrArg Prod.fst hh)

def encodedTwoRootEdges (S : Finset (Sym2 V)) (I J : Finset V) (uv : Bool) : Finset (Sym2 (V⊕Bool)) :=
  (S.image encodedExteriorEdge∪I.image (encodedSpoke true)∪J.image (encodedSpoke false))∪
    (if uv then {encodedRootEdge} else ∅)

omit [Fintype V] in
theorem encodedTwoRootEdges_card (S : Finset (Sym2 V)) (I J : Finset V) (uv : Bool) :
    (encodedTwoRootEdges S I J uv).card=S.card+I.card+J.card+(if uv then 1 else 0) := by
  have hI : Disjoint (S.image encodedExteriorEdge) (I.image (encodedSpoke true)) := by
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h₁
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h₂
    exact encodedExterior_ne_spoke a true x (ha.trans hx.symm)
  have hJ : Disjoint (S.image encodedExteriorEdge∪I.image (encodedSpoke true)) (J.image (encodedSpoke false)) := by
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp h₂
    rcases Finset.mem_union.mp h₁ with h₁|h₁
    · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h₁
      exact encodedExterior_ne_spoke a false y (ha.trans hy.symm)
    · obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h₁
      exact encodedSpoke_true_ne_false x y (hx.trans hy.symm)
  have hR : Disjoint (S.image encodedExteriorEdge∪I.image (encodedSpoke true)∪J.image (encodedSpoke false))
      (if uv then {encodedRootEdge} else ∅) := by
    cases uv
    · simp
    · apply Finset.disjoint_left.mpr
      intro e h₁ h₂
      have he : e=encodedRootEdge := Finset.mem_singleton.mp h₂
      rcases Finset.mem_union.mp h₁ with h₁|h₁
      · rcases Finset.mem_union.mp h₁ with h₁|h₁
        · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h₁
          exact encodedExterior_ne_bridge a (ha.trans he)
        · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h₁
          exact encodedSpoke_ne_bridge true a (ha.trans he)
      · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h₁
        exact encodedSpoke_ne_bridge false a (ha.trans he)
  unfold encodedTwoRootEdges
  rw [Finset.card_union_of_disjoint hR,Finset.card_union_of_disjoint hJ,Finset.card_union_of_disjoint hI]
  rw [Finset.card_image_of_injective _ encodedExteriorEdge_injective,
    Finset.card_image_of_injective _ (encodedSpoke_injective true),
    Finset.card_image_of_injective _ (encodedSpoke_injective false)]
  cases uv <;> simp

omit [Fintype V] in
theorem encodedTwoRootEdges_exterior (S : Finset (Sym2 V)) (I J : Finset V) (uv : Bool)
    (e : Sym2 V) : encodedExteriorEdge e∈encodedTwoRootEdges S I J uv ↔ e∈S := by
  unfold encodedTwoRootEdges
  simp only [Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (((⟨z,hz,h⟩|⟨x,_,hx⟩)|⟨x,_,hx⟩)|hR)
    · exact encodedExteriorEdge_injective h ▸ hz
    · exact (encodedExterior_ne_spoke e true x hx.symm).elim
    · exact (encodedExterior_ne_spoke e false x hx.symm).elim
    · cases uv
      · simp at hR
      · exact (encodedExterior_ne_bridge e (Finset.mem_singleton.mp hR)).elim
  · intro he
    exact Or.inl (Or.inl (Or.inl ⟨e,he,rfl⟩))

omit [Fintype V] in
theorem encodedTwoRootEdges_spoke_true (S : Finset (Sym2 V)) (I J : Finset V) (uv : Bool)
    (x : V) : encodedSpoke true x∈encodedTwoRootEdges S I J uv ↔ x∈I := by
  unfold encodedTwoRootEdges
  simp only [Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (((⟨z,_,h⟩|⟨y,hy,he⟩)|⟨y,_,he⟩)|hR)
    · exact (encodedExterior_ne_spoke z true x h).elim
    · exact encodedSpoke_injective true he ▸ hy
    · exact (encodedSpoke_true_ne_false x y he.symm).elim
    · cases uv
      · simp at hR
      · exact (encodedSpoke_ne_bridge true x (Finset.mem_singleton.mp hR)).elim
  · intro hx
    exact Or.inl (Or.inl (Or.inr ⟨x,hx,rfl⟩))

omit [Fintype V] in
theorem encodedTwoRootEdges_spoke_false (S : Finset (Sym2 V)) (I J : Finset V) (uv : Bool)
    (x : V) : encodedSpoke false x∈encodedTwoRootEdges S I J uv ↔ x∈J := by
  unfold encodedTwoRootEdges
  simp only [Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (((⟨z,_,h⟩|⟨y,_,he⟩)|⟨y,hy,he⟩)|hR)
    · exact (encodedExterior_ne_spoke z false x h).elim
    · exact (encodedSpoke_true_ne_false y x he).elim
    · exact encodedSpoke_injective false he ▸ hy
    · cases uv
      · simp at hR
      · exact (encodedSpoke_ne_bridge false x (Finset.mem_singleton.mp hR)).elim
  · intro hx
    exact Or.inl (Or.inr ⟨x,hx,rfl⟩)

omit [Fintype V] in
theorem encodedTwoRootEdges_bridge (S : Finset (Sym2 V)) (I J : Finset V) (uv : Bool) :
    encodedRootEdge∈encodedTwoRootEdges S I J uv ↔ uv=true := by
  unfold encodedTwoRootEdges
  simp only [Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (((⟨z,_,h⟩|⟨y,_,he⟩)|⟨y,_,he⟩)|hR)
    · exact (encodedExterior_ne_bridge z h).elim
    · exact (encodedSpoke_ne_bridge true y he).elim
    · exact (encodedSpoke_ne_bridge false y he).elim
    · cases uv <;> simp_all
  · intro h
    exact Or.inr (by simp [h])

omit [Fintype V] [DecidableEq V] in
theorem encodedRootLoop_eq_neither (b : Bool) (e : Sym2 V) (c : Bool) (x : V) :
    Sym2.mk (Sum.inr b,Sum.inr b)≠encodedExteriorEdge e ∧
    Sym2.mk (Sum.inr b,Sum.inr b)≠encodedSpoke c x ∧
    Sym2.mk (Sum.inr b,Sum.inr b)≠(encodedRootEdge : Sym2 (V⊕Bool)) := by
  constructor
  · refine Sym2.inductionOn e ?_
    intro z w h
    rcases Sym2.mk_eq_mk_iff.mp h with hh|hh <;> exact Sum.noConfusion (congrArg Prod.fst hh)
  · constructor
    · intro h
      rcases Sym2.mk_eq_mk_iff.mp h with hh|hh
      · exact Sum.noConfusion (congrArg Prod.fst hh)
      · exact Sum.noConfusion (congrArg Prod.snd hh)
    · intro h
      rcases Sym2.mk_eq_mk_iff.mp h with hh|hh <;>
        have h₁ := Sum.inr.inj (congrArg Prod.fst hh) <;>
        have h₂ := Sum.inr.inj (congrArg Prod.snd hh) <;> simp_all

omit [Fintype V] in
theorem encodedTwoRootEdges_loop (S : Finset (Sym2 V)) (I J : Finset V) (uv b : Bool) :
    Sym2.mk (Sum.inr b,Sum.inr b)∉encodedTwoRootEdges S I J uv := by
  unfold encodedTwoRootEdges
  simp only [Finset.mem_union,Finset.mem_image]
  rintro (((⟨z,_,h⟩|⟨y,_,he⟩)|⟨y,_,he⟩)|hR)
  · exact (encodedRootLoop_eq_neither b z b (physicalU z)).1 h.symm
  · exact (encodedRootLoop_eq_neither b (Sym2.mk (y,y)) true y).2.1 he.symm
  · exact (encodedRootLoop_eq_neither b (Sym2.mk (y,y)) false y).2.1 he.symm
  · cases uv
    · simp at hR
    · have hh := Finset.mem_singleton.mp hR
      rcases Sym2.mk_eq_mk_iff.mp hh with h|h <;>
        have h₁ := Sum.inr.inj (congrArg Prod.fst h) <;>
        have h₂ := Sum.inr.inj (congrArg Prod.snd h) <;> simp_all

theorem allFullHost_pinnedTwoRows (S : Finset (Sym2 V)) (I J : Finset V) (uv : Bool)
    (hS : ∀ e∈S,¬e.IsDiag) :
    allFullHost (pinnedTwoRowGraph S I J uv) (pinnedTwoRowGraph_symm S I J uv)=encodedTwoRootEdges S I J uv := by
  ext e
  refine Sym2.inductionOn e ?_
  intro x y
  simp only [allFullHost,allOffDiagonal,Finset.mem_filter,Finset.mem_univ,true_and,
    Sym2.mk_isDiag_iff]
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change (Sum.inl x ≠ Sum.inl y ∧ decide (Sym2.mk (x,y)∈S)=true) ↔
        encodedExteriorEdge (Sym2.mk (x,y))∈encodedTwoRootEdges S I J uv
      rw [encodedTwoRootEdges_exterior,decide_eq_true_eq]
      exact ⟨And.right,fun h=>⟨fun hh=>hS _ h (Sym2.mk_isDiag_iff.mpr (Sum.inl.inj hh)),h⟩⟩
    | inr b =>
      change (Sum.inl x ≠ Sum.inr b ∧ decide (x∈rowChoice I J b)=true) ↔
        encodedSpoke b x∈encodedTwoRootEdges S I J uv
      cases b <;> simp [rowChoice,encodedTwoRootEdges_spoke_true,encodedTwoRootEdges_spoke_false]
  | inr b =>
    cases y with
    | inl x =>
      change (Sum.inr b ≠ Sum.inl x ∧ decide (x∈rowChoice I J b)=true) ↔
        Sym2.mk (Sum.inr b,Sum.inl x)∈encodedTwoRootEdges S I J uv
      rw [show Sym2.mk (Sum.inr b,Sum.inl x)=encodedSpoke b x from Sym2.eq_swap]
      cases b <;> simp [rowChoice,encodedTwoRootEdges_spoke_true,encodedTwoRootEdges_spoke_false]
    | inr c =>
      change (Sum.inr b ≠ Sum.inr c ∧ (if b=c then false else uv)=true) ↔
        Sym2.mk (Sum.inr b,Sum.inr c)∈encodedTwoRootEdges S I J uv
      cases b <;> cases c
      · simp [encodedTwoRootEdges_loop]
      · simp [encodedRootEdge,←encodedTwoRootEdges_bridge S I J uv]
      · rw [show Sym2.mk (Sum.inr true,Sum.inr false)=(encodedRootEdge : Sym2 (V⊕Bool)) from Sym2.eq_swap]
        simp [encodedTwoRootEdges_bridge]
      · simp [encodedTwoRootEdges_loop]

end JSP960.BookPrivateCavity.SameM

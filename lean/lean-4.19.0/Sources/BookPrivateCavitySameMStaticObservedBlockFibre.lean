module

public import BookPrivateCavitySameMStaticObservedSampleDrop
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir
variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

local instance (A : V → V → Bool) (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) :
    DecidableRel (staticBoolSimpleGraph A hs hl).Adj := fun x y=>inferInstanceAs (Decidable (A x y=true))

theorem bool_simpleGraph_edgeFinset (A : V → V → Bool) (hs : ∀ x y,A x y=A y x)
    (hl : ∀ x,A x x=false) :
    (staticBoolSimpleGraph A hs hl).edgeFinset=allFullHost A hs := by
  classical
  ext e
  refine Sym2.inductionOn e ?_
  intro x y
  rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
  change A x y = true ↔ _
  unfold allFullHost allOffDiagonal
  constructor
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,h⟩
    intro hd
    have hxy := Sym2.mk_isDiag_iff.mp hd
    subst y
    exact Bool.false_ne_true ((hl x).symm.trans h)
  · intro h
    exact (Finset.mem_filter.mp h).2

theorem bool_degree_sum_edges (A : V → V → Bool) (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) :
    (∑ x,graphVertexDeg A x)=2*(allFullHost A hs).card := by
  classical
  let G := staticBoolSimpleGraph A hs hl
  have hD (x : V) : G.degree x=graphVertexDeg A x := by
    have he : G.neighborFinset x = (Finset.univ.filter fun y=>A x y=true) := by
      ext y
      rw [SimpleGraph.mem_neighborFinset,Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_univ _,h⟩,And.right⟩
    rw [SimpleGraph.degree,he]
    unfold graphVertexDeg
    rw [←Finset.sum_filter]
    simp
  rw [←bool_simpleGraph_edgeFinset A hs hl]
  change _=2*G.edgeFinset.card
  exact (Finset.sum_congr rfl (fun x _=>(hD x).symm)).trans G.sum_degrees_eq_twice_card_edges

def reindexAdjacency {A B : Type*} (e : A≃B) (a : A → A → Bool) : B → B → Bool :=
  fun u v=>a (e.symm u) (e.symm v)

theorem graphVertexDeg_reindex {A B : Type*} [Fintype A] [Fintype B] (e : A≃B) (a : A → A → Bool) (x : A) :
    graphVertexDeg (reindexAdjacency e a) (e x)=graphVertexDeg a x := by
  unfold graphVertexDeg reindexAdjacency
  simp only [e.symm_apply_apply]
  exact e.symm.sum_comp (fun y=>(if a x y then (1:ℕ) else 0))

theorem reindex_adj_degree_total {A B : Type*} [Fintype A] [Fintype B] (e : A≃B) (a : A → A → Bool) :
    (∑ x,graphVertexDeg (reindexAdjacency e a) x)=(∑ x,graphVertexDeg a x) := by
  rw [←e.sum_comp (fun x=>graphVertexDeg (reindexAdjacency e a) x)]
  exact Finset.sum_congr rfl fun x _=>graphVertexDeg_reindex e a x

noncomputable local instance (w : (I×Bool)↪(V⊕Bool)) : Fintype (rootOutside w) :=
  @Subtype.fintype _ _ (fun _=>Classical.propDecidable _) _

noncomputable def emptyBlockRecolour (w : (I×Bool)↪(V⊕Bool))
    (A : rootOutside w → rootOutside w → Bool) (r : I → Bool → rootOutside w → Bool) :
    (V⊕Bool) → (V⊕Bool) → Bool :=
  reindexAdjacency (rootBlockHostEquiv w) (multiRootGraph A r)

omit [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem emptyBlockRecolour_sym (w : (I×Bool)↪(V⊕Bool))
    (A : rootOutside w → rootOutside w → Bool) (r : I → Bool → rootOutside w → Bool)
    (hs : ∀ x y,A x y=A y x) : ∀ x y,emptyBlockRecolour w A r x y=emptyBlockRecolour w A r y x := by
  intro x y
  unfold emptyBlockRecolour reindexAdjacency
  rcases (rootBlockHostEquiv w).symm x with x|x <;>
    rcases (rootBlockHostEquiv w).symm y with y|y <;> simp [multiRootGraph,hs]

omit [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem emptyBlockRecolour_loop (w : (I×Bool)↪(V⊕Bool))
    (A : rootOutside w → rootOutside w → Bool) (r : I → Bool → rootOutside w → Bool)
    (hl : ∀ x,A x x=false) : ∀ x,emptyBlockRecolour w A r x x=false := by
  intro x
  unfold emptyBlockRecolour reindexAdjacency
  rcases (rootBlockHostEquiv w).symm x with x|x <;> simp [multiRootGraph,hl]

omit [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem emptyBlockRecolour_decode (w : (I×Bool)↪(V⊕Bool))
    (A : rootOutside w → rootOutside w → Bool) (r : I → Bool → rootOutside w → Bool) :
    blockExterior (emptyBlockRecolour w A r) w=A ∧ blockRow (emptyBlockRecolour w A r) w=r ∧
      ∀ a b,emptyBlockRecolour w A r (w a) (w b)=false := by
  let e := rootBlockHostEquiv w
  have hX (x : rootOutside w) : e.symm x.1=Sum.inr x :=
    e.symm_apply_eq.mpr (rootBlockHostEquiv_apply_outside w x).symm
  have hB (a : I×Bool) : e.symm (w a)=Sum.inl a :=
    e.symm_apply_eq.mpr (rootBlockHostEquiv_apply_root w a.1 a.2).symm
  refine ⟨?_,?_,?_⟩
  · funext x y
    change multiRootGraph A r (e.symm x.1) (e.symm y.1)=_
    rw [hX,hX]
    rfl
  · funext i b x
    change multiRootGraph A r (e.symm (w (i,b))) (e.symm x.1)=_
    rw [hB,hX]
    rfl
  · intro a b
    change multiRootGraph A r (e.symm (w a)) (e.symm (w b))=_
    rw [hB,hB]
    rfl

omit [DecidableEq I] in
theorem emptyBlockRecolour_roundtrip {k : ℕ} (w : (I×Bool)↪(V⊕Bool)) (G : StaticParityGraphType V k)
    (hEmpty : ∀ a b,G.1 (w a) (w b)=false) :
    emptyBlockRecolour w (blockExterior G.1 w) (blockRow G.1 w)=G.1 := by
  unfold emptyBlockRecolour
  rw [←emptyRootBlock_exact G.1 w G.2.1 hEmpty]
  funext x y
  simp [reindexAdjacency]

omit [DecidableEq I] in
theorem emptyBlock_true_rows_admissible {k : ℕ}
    (w : (I×Bool)↪(V⊕Bool)) (G : StaticParityGraphType V k)
    (hEmpty : ∀ a b,G.1 (w a) (w b)=false) :
    ∀ i,colourPairAllowed (blockExterior G.1 w) (blockRow G.1 w i) (blockRow G.1 w i) k := by
  let a := blockExterior G.1 w
  let r := blockRow G.1 w
  let e := rootBlockHostEquiv w
  have hDeg (i : I) (b : Bool) :
      graphVertexDeg G.1 (w (i,b))=(∑ x,if r i b x then 1 else 0) := by
    calc
      _ = graphVertexDeg (emptyBlockRecolour w a r) (e (Sum.inl (i,b))) := by
        rw [rootBlockHostEquiv_apply_root,emptyBlockRecolour_roundtrip w G hEmpty]
      _ = graphVertexDeg (multiRootGraph a r) (Sum.inl (i,b)) :=
        graphVertexDeg_reindex e _ _
      _ = _ := multiRoot_degree_root a r i b
  intro i
  unfold colourPairAllowed
  refine ⟨fun _=>rfl,?_,?_⟩
  · intro b
    rw [←hDeg]
    exact G.2.2.2.2 _
  · intro b x y hx hy hxy
    exact G.2.2.2.1 (w (i,b)) x.1 y.1 hx hy hxy

noncomputable def literalEmptyBlockKey {k : ℕ} (w : (I×Bool)↪(V⊕Bool)) (G : StaticParityGraphType V k) :=
  (blockExterior G.1 w, (fun a b=>G.1 (w a) (w b)),extIncident (blockRow G.1 w),staticGraphEdgeCount G)

omit [DecidableEq I] in
theorem emptyBlockRecolour_staticParity {k : ℕ} (w : (I×Bool)↪(V⊕Bool)) (G : StaticParityGraphType V k)
    (hEmpty : ∀ a b,G.1 (w a) (w b)=false)
    (r : I → Bool → rootOutside w → Bool)
    (hr : ∀ i,colourPairAllowed (blockExterior G.1 w) (blockRow G.1 w i) (r i) k) :
    StaticParityGraph k (emptyBlockRecolour w (blockExterior G.1 w) r) := by
  let A := blockExterior G.1 w
  let r₀ := blockRow G.1 w
  let e := rootBlockHostEquiv w
  have hA : triangleFreeBool A := fun x y z=>G.2.2.2.1 x.1 y.1 z.1
  have H := (multiRoot_colour_fibre_factor A r₀ r k hA).mpr hr
  refine ⟨emptyBlockRecolour_sym w A r (fun x y=>G.2.1 x.1 y.1),
    emptyBlockRecolour_loop w A r (fun x=>G.2.2.1 x.1),?_ ,?_⟩
  · intro x y z
    exact H.2.2.1 (e.symm x) (e.symm y) (e.symm z)
  · intro x
    obtain ⟨t,rfl⟩ := e.surjective x
    change graphVertexDeg (reindexAdjacency e (multiRootGraph A r)) (e t)%2=k
    rw [graphVertexDeg_reindex]
    cases t with
    | inl a => exact H.2.1 a.1 a.2
    | inr x =>
      have hDeg :
          graphVertexDeg (multiRootGraph A r) (Sum.inr x)=
          graphVertexDeg (multiRootGraph A r₀) (Sum.inr x) :=
        multiRoot_exterior_degrees_unchanged A r r₀ (fun i x=>H.1 i x) x
      rw [hDeg,←graphVertexDeg_reindex e _]
      change graphVertexDeg (emptyBlockRecolour w (blockExterior G.1 w) (blockRow G.1 w)) (e (Sum.inr x))%2=k
      rw [emptyBlockRecolour_roundtrip w G hEmpty]
      exact G.2.2.2.2 _

noncomputable def emptyBlockRecolourGraph {k : ℕ} (w : (I×Bool)↪(V⊕Bool)) (G : StaticParityGraphType V k)
    (hEmpty : ∀ a b,G.1 (w a) (w b)=false)
    (r : I → Bool → rootOutside w → Bool)
    (hr : ∀ i,colourPairAllowed (blockExterior G.1 w) (blockRow G.1 w i) (r i) k) :
    StaticParityGraphType V k :=
  ⟨emptyBlockRecolour w (blockExterior G.1 w) r,emptyBlockRecolour_staticParity w G hEmpty r hr⟩

omit [DecidableEq I] in
theorem emptyBlockRecolour_edge_count {k : ℕ} (w : (I×Bool)↪(V⊕Bool)) (G : StaticParityGraphType V k)
    (hEmpty : ∀ a b,G.1 (w a) (w b)=false)
    (r : I → Bool → rootOutside w → Bool)
    (hr : ∀ i,colourPairAllowed (blockExterior G.1 w) (blockRow G.1 w i) (r i) k) :
    staticGraphEdgeCount (emptyBlockRecolourGraph w G hEmpty r hr)=staticGraphEdgeCount G := by
  let A := blockExterior G.1 w
  let r₀ := blockRow G.1 w
  let e := rootBlockHostEquiv w
  let T := emptyBlockRecolourGraph w G hEmpty r hr
  have hA : triangleFreeBool A := fun x y z=>G.2.2.2.1 x.1 y.1 z.1
  have H := (multiRoot_colour_fibre_factor A r₀ r k hA).mpr hr
  have he : (∑ x,graphVertexDeg T.1 x)=(∑ x,graphVertexDeg G.1 x) := by
    change (∑ x,graphVertexDeg (reindexAdjacency e (multiRootGraph A r)) x)=_
    rw [←emptyBlockRecolour_roundtrip w G hEmpty,reindex_adj_degree_total]
    change _=(∑ x,graphVertexDeg (reindexAdjacency e (multiRootGraph A r₀)) x)
    rw [reindex_adj_degree_total,Fintype.sum_sum_type,Fintype.sum_sum_type]
    congr 1
    · rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
      simp_rw [multiRoot_degree_root]
      have h := H.2.2.2
      unfold multiRootSpokeCount at h
      simp [Fintype.univ_bool,Nat.add_comm] at h ⊢
      exact h
    · exact Finset.sum_congr rfl (fun x _=>multiRoot_exterior_degrees_unchanged A r r₀ (fun i x=>H.1 i x) x)
  rw [bool_degree_sum_edges T.1 T.2.1 T.2.2.1,bool_degree_sum_edges G.1 G.2.1 G.2.2.1] at he
  exact Fin.ext (by change (allFullHost T.1 T.2.1).card=(allFullHost G.1 G.2.1).card; omega)

noncomputable def literalEmptyBlockFibreEquiv {k : ℕ} (w : (I×Bool)↪(V⊕Bool)) (G : StaticParityGraphType V k)
    (hEmpty : ∀ a b,G.1 (w a) (w b)=false) :
    {r : I → Bool → rootOutside w → Bool //
      ∀ i,colourPairAllowed (blockExterior G.1 w) (blockRow G.1 w i) (r i) k} ≃
    {H : StaticParityGraphType V k // literalEmptyBlockKey w H=literalEmptyBlockKey w G} where
  toFun r := ⟨emptyBlockRecolourGraph w G hEmpty r.1 r.2,by
    let T := emptyBlockRecolourGraph w G hEmpty r.1 r.2
    let A := blockExterior G.1 w
    let r₀ := blockRow G.1 w
    obtain ⟨hA,hRows,hBlock⟩ := emptyBlockRecolour_decode w A r.1
    have he : (fun a b=>T.1 (w a) (w b))=(fun a b=>G.1 (w a) (w b)) := by
      funext a b
      exact (hBlock a b).trans (hEmpty a b).symm
    have hInc : extIncident r.1=extIncident r₀ := by
      funext i x
      exact (r.2 i).1 x
    change (blockExterior T.1 w, (fun a b=>T.1 (w a) (w b)),extIncident (blockRow T.1 w),
      staticGraphEdgeCount T)=(A,(fun a b=>G.1 (w a) (w b)),extIncident r₀,staticGraphEdgeCount G)
    have hh : blockExterior T.1 w=A := hA
    have hh' : blockRow T.1 w=r.1 := hRows
    rw [hh,he,hh',hInc,emptyBlockRecolour_edge_count]⟩
  invFun H := ⟨blockRow H.1.1 w,by
    have hA := congrArg Prod.fst H.2
    have hBlock := congrArg (fun key=>key.2.1) H.2
    have hInc := congrArg (fun key=>key.2.2.1) H.2
    have hEmpty' (a b : I×Bool) : H.1.1 (w a) (w b)=false :=
      (congrFun (congrFun hBlock a) b).trans (hEmpty a b)
    have h := emptyBlock_true_rows_admissible w H.1 hEmpty'
    intro i
    exact ⟨fun x=>congrFun (congrFun hInc i) x,(h i).2.1,by
      have hA' : blockExterior H.1.1 w=blockExterior G.1 w := hA
      rw [←hA']
      exact (h i).2.2⟩⟩
  left_inv r := by
    apply Subtype.ext
    exact (emptyBlockRecolour_decode w (blockExterior G.1 w) r.1).2.1
  right_inv H := by
    apply Subtype.ext
    apply Subtype.ext
    have hA := congrArg Prod.fst H.2
    have hBlock := congrArg (fun key=>key.2.1) H.2
    have hEmpty' (a b : I×Bool) : H.1.1 (w a) (w b)=false :=
      (congrFun (congrFun hBlock a) b).trans (hEmpty a b)
    change emptyBlockRecolour w (blockExterior G.1 w) (blockRow H.1.1 w)=H.1.1
    have hA' : blockExterior H.1.1 w=blockExterior G.1 w := hA
    rw [←hA',emptyBlockRecolour_roundtrip w H.1 hEmpty']

end JSP960.BookPrivateCavity.SameM

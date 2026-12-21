module

public import TrueFourCycleNativeTetraGreedyRoles
public import TrueFourCycleNativeTetraOriginalToEffective
public import TrueFourCycleNativeTetraFullDisabledExterior
@[expose] public section

/-! The tetra role order is pinned by the three labelled base
edges, irrespective of the accepted prefix or the outside label.
This makes the aggregate exterior query use the actual three roots
and fixed horizons, never a random reranking of live clocks. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeTetraBaseEdge (T : Offer) (i : Fin 3) : Edge :=
  ![(T.b,T.c),(T.a,T.c),(T.a,T.b)] i

theorem tetra_base_edges (T : Offer) (z : ℕ) (i : Fin 3) :
    tetraRoleEdge T z (.inl i)=nativeTetraBaseEdge T i := by
  fin_cases i <;> simp [tetraRoleEdge,nativeTetraBaseEdge,tetraLeft,tetraRight,tetraSeedVertex,edge,
    min_eq_left T.ab.le,max_eq_right T.ab.le,min_eq_left T.bc.le,max_eq_right T.bc.le,
    min_eq_left (T.ab.trans T.bc).le,max_eq_right (T.ab.trans T.bc).le]

theorem native_tetra_base_edge_mem (T : Offer) (i : Fin 3) :
    nativeTetraBaseEdge T i∈faceEdges T := by
  fin_cases i <;> simp [nativeTetraBaseEdge,faceEdges,Offer.edges]

def nativeTetraBaseSlots (T : Offer) : Fin 3≃{e // e∈faceEdges T} := by
  classical
  let f (i : Fin 3) : {e // e∈faceEdges T} := ⟨nativeTetraBaseEdge T i,native_tetra_base_edge_mem T i⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j h
    let z := T.c+1
    have hz : z∉faceVerts T := by
      unfold z faceVerts
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      have hAB := T.ab
      have hBC := T.bc
      omega
    apply Sum.inl.inj (β:=Fin 3)
    apply tetra_role_edges_injective T z hz
    simpa only [tetra_base_edges] using congrArg (fun e : {e // e ∈ faceEdges T} => e.val) h
  · intro e
    have hh : e.val=(T.a,T.b)∨e.val=(T.a,T.c)∨e.val=(T.b,T.c) := by
      simpa only [faceEdges,Offer.edges,List.toFinset_cons,List.toFinset_nil,Finset.mem_insert,
        Finset.not_mem_empty,or_false,false_or,or_left_comm,or_assoc,or_comm] using e.property
    rcases hh with ha|hb|hc
    · exact ⟨2,Subtype.ext ha.symm⟩
    · exact ⟨1,Subtype.ext hb.symm⟩
    · exact ⟨0,Subtype.ext hc.symm⟩

def nativeTetraOriginalRootPerm {T : Offer} (roots : Fin 3→{e // e∈faceEdges T})
    (h : Function.Injective roots) : Equiv.Perm (Fin 3) := by
  let f (i : Fin 3) := (nativeTetraBaseSlots T).symm (roots i)
  have hi : Function.Injective f := fun _ _ hh=>h ((nativeTetraBaseSlots T).symm.injective hh)
  exact Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩

theorem native_tetra_original_root_perm_exact {T : Offer}
    (roots : Fin 3→{e // e∈faceEdges T}) (h : Function.Injective roots) (i : Fin 3) :
    nativeTetraBaseEdge T (nativeTetraOriginalRootPerm roots h i)=(roots i).val := by
  change ((nativeTetraBaseSlots T) ((nativeTetraBaseSlots T).symm (roots i))).val=(roots i).val
  rw [Equiv.apply_symm_apply]

def nativeTetraCanonicalVertices {n : ℕ} (T : Offer) (z : Fin n)
    (hz : z.val∉faceVerts T) (hT : ∀ a∈faceVerts T,a<n) : TetraNativeV n :=
  ⟨insert z.val (faceVerts T),by rw [Finset.card_insert_of_not_mem hz,faceVerts_card],
    fun a ha=>by
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact z.isLt
      · exact hT _ ha⟩

def nativeTetraCanonicalEdgeRoots {n : ℕ} (T : Offer) (z : Fin n)
    (hz : z.val∉faceVerts T) (hT : ∀ a∈faceVerts T,a<n)
    (roots : Fin 3→{e // e∈faceEdges T}) :
    Fin 3→↑(tetraNamedSeed (nativeTetraCanonicalVertices T z hz hT).val) :=
  fun i=>⟨(roots i).val,
    (triangle_edges_subset_tetra_iff_vertices T _).mpr (Finset.subset_insert _ _) (roots i).property⟩

theorem native_disabled_tetra_role_base_exact {n : ℕ} {α : ℝ} {all : Finset Offer} {G : Graph}
    (hG : NativeTerminalEndpoint n α all G) (T : Offer) (z : ℕ) (hz : z∉faceVerts T)
    (hLive : tetraNamedSeed (insert z (faceVerts T))⊆G.toFinset)
    (roots : Fin 3→{e // e∈faceEdges T}) (h : Function.Injective roots) (i : Fin 3) :
    ((make_native_disabled_tetra_roles hG T z hz hLive).ports (.inl
      (nativeTetraOriginalRootPerm roots h i))).val=(roots i).val := by
  change tetraRoleEdge T z (.inl (nativeTetraOriginalRootPerm roots h i))=(roots i).val
  rw [tetra_base_edges,native_tetra_original_root_perm_exact]

end
end JSP960.TrueFourCycle

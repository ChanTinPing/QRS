module

public import CriticalQueryActualLateNativeHoleReadout
public import CriticalQueryTrueResidualForestNativeJansonActual
@[expose] public section

/-! The same quota slice now transports the intrinsic no-chordless-core
event exactly, not via a probabilistic approximation or guessed order law. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization
open scoped Classical
noncomputable section

def nativeIntrinsicCoreTest {I : Type*} (G : SimpleGraph I) (L : ℕ→Prop) : Prop :=
  ∃ m,3≤m+1 ∧ L (m+1) ∧ ∃ e : Fin (m+1)↪I,
    (∀ i,G.Adj (e i) (e (i+1))) ∧
    (∀ i j,G.Adj (e i) (e j)→j=i+1 ∨ j=i-1)

theorem native_intrinsic_core_map {I J : Type*} {A : SimpleGraph I} {B : SimpleGraph J}
    (e : A↪g B) (L : ℕ→Prop) (h : nativeIntrinsicCoreTest A L) :
    nativeIntrinsicCoreTest B L := by
  obtain ⟨m,hm,hL,w,hR,hC⟩ := h
  let g := w.trans e.toEmbedding
  refine ⟨m,hm,hL,g,?_,?_⟩
  · intro i
    exact e.map_rel_iff.mpr (hR i)
  · intro i j hij
    exact hC i j (e.map_rel_iff.mp hij)

theorem native_intrinsic_core_iso {I J : Type*} {A : SimpleGraph I} {B : SimpleGraph J}
    (e : A≃g B) (L : ℕ→Prop) :
    nativeIntrinsicCoreTest A L ↔ nativeIntrinsicCoreTest B L := by
  exact ⟨native_intrinsic_core_map e.toRelEmbedding L,native_intrinsic_core_map e.symm.toRelEmbedding L⟩

theorem native_core_test_induced_iff_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (L : ℕ→Prop) :
    nativeIntrinsicCoreTest (G.induce (S:Set V)) L ↔
      ∃ C⊆S,L C.card ∧ forestChordlessCycleSupport G C := by
  constructor
  · rintro ⟨m,hm,hL,e,hA,hC⟩
    let g := e.trans (Function.Embedding.subtype (fun x=>x∈(S:Set V)))
    let C := (univ : Finset (Fin (m+1))).image g
    have hCS : C⊆S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (e i).property
    have hCard : C.card=m+1 := by
      simp only [C,card_image_of_injective _ g.injective,card_univ,Fintype.card_fin]
    exact ⟨C,hCS,hCard.symm ▸ hL,⟨m,hm,g,hA,hC,rfl⟩⟩
  · rintro ⟨C,hC,hL,m,hm,e,hA,hE,hV⟩
    let g : Fin (m+1)↪(S:Set V) :=
      ⟨fun i=>⟨e i,hC (hV ▸ mem_image_of_mem _ (mem_univ i))⟩,fun i j h=>e.injective (congrArg Subtype.val h)⟩
    have hCard : C.card=m+1 := by rw [←hV,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
    exact ⟨m,hm,hCard ▸ hL,g,hA,hE⟩

theorem native_labelled_hole_no_intrinsic_core_exact
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) (hk : k≤U.card) (d : V) (L : ℕ→Prop) :
    probability (nativeHostHoleLabelledLaw G U k hk d) (fun E=>¬nativeIntrinsicCoreTest (nativeGraphOfPairs E) L)=
      sliceMean U k (fun S=>if ¬∃ C⊆S,L C.card ∧ forestChordlessCycleSupport G C then 1 else 0) := by
  classical
  rw [probability_eq_pathMean_indicator]
  let f (I : Type) (A : SimpleGraph I) : ℝ := if ¬nativeIntrinsicCoreTest A L then 1 else 0
  calc
    _ = pathMean (nativeHostHoleLabelledLaw G U k hk d) (fun E=>f _ (nativeGraphOfPairs E)) := by
      apply congrArg (pathMean (nativeHostHoleLabelledLaw G U k hk d))
      funext E
      by_cases h : nativeIntrinsicCoreTest (nativeGraphOfPairs E) L <;> simp [f,h]
    _ = sliceMean U k (fun S=>f (↥S) (G.induce (S:Set V))) := by
      apply native_labelled_hole_intrinsic_graph_mean
      intro I J A B e
      unfold f
      have hh := native_intrinsic_core_iso e L
      by_cases ha : nativeIntrinsicCoreTest A L
      · simp [ha,hh.mp ha]
      · have hb : ¬nativeIntrinsicCoreTest B L := fun h=>ha (hh.mpr h)
        simp [ha,hb]
    _ = _ := by
      apply congrArg (sliceMean U k)
      funext S
      unfold f
      by_cases h : ∃ C⊆S,L C.card ∧ forestChordlessCycleSupport G C
      · simp [h,(native_core_test_induced_iff_subset G S L).mpr h]
      · simp [h,show ¬nativeIntrinsicCoreTest (G.induce (S:Set V)) L from fun z=>h ((native_core_test_induced_iff_subset G S L).mp z)]

#print axioms native_core_test_induced_iff_subset
#print axioms native_labelled_hole_no_intrinsic_core_exact
end
end JSP960.CriticalQuery.FixedSample

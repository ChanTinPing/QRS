module

public import CriticalQueryActualLateNativeTrueSpliceTVRow
public import CriticalQueryActualLateNativeReferenceGraphAtStop
public import Mathlib.Combinatorics.SimpleGraph.Maps
@[expose] public section

/-! Exact transport from the physical same-quota slice to readouts
of its canonically labelled induced adjacency. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_labelled_hole_as_unlabelled_slice_random_readout
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (k : ℕ) (hk : k≤U.card) (d : V) (f : Finset (Fin k×Fin k)→ℝ) :
    pathMean (nativeHostHoleLabelledLaw G U k hk d) f=
      sliceMean U k (fun S=>pathMean (uniformFinite (Equiv.Perm (Fin k)))
        (fun σ=>f ((nativeOrdinalSamplePairs G k d S).image (Prod.map σ σ)))) := by
  unfold nativeHostHoleLabelledLaw nativeHostHoleOrdinalLaw
  rw [native_roll_closed_hole_mean,pathMean_mapLaw,pathMean_sliceLaw]
  apply congrArg (sliceMean U k)
  funext S
  simp only [Function.comp_apply,uniformlyRelabelPairs,pathMean_mapLaw]
  rfl

theorem native_labelled_hole_isomorphic_score_mean
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (k : ℕ) (hk : k≤U.card) (d : V) (f : Finset (Fin k×Fin k)→ℝ)
    (hInv : ∀ E (σ : Equiv.Perm (Fin k)),f (E.image (Prod.map σ σ))=f E) :
    pathMean (nativeHostHoleLabelledLaw G U k hk d) f=
      sliceMean U k (fun S=>f (nativeOrdinalSamplePairs G k d S)) := by
  rw [native_labelled_hole_as_unlabelled_slice_random_readout]
  apply congrArg (sliceMean U k)
  funext S
  rw [show (fun σ : Equiv.Perm (Fin k)=>f ((nativeOrdinalSamplePairs G k d S).image (Prod.map σ σ)))=
      fun _=>f (nativeOrdinalSamplePairs G k d S) by funext σ; apply hInv]
  exact finite_path_mean_const _ _

/-- Symmetrizing and suppressing loops is immaterial on pair lists emitted
by the actual graph; it makes the readout total on all finite bit tables. -/
def nativeGraphOfPairs {I : Type*} [DecidableEq I] (E : Finset (I×I)) : SimpleGraph I where
  Adj x y := x≠y ∧ (x,y)∈E ∧ (y,x)∈E
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := ⟨fun x h=>h.1 rfl⟩

def nativeGraphOfPairsRelabel {I : Type*} [DecidableEq I]
    (E : Finset (I×I)) (σ : Equiv.Perm I) :
    nativeGraphOfPairs E ≃g nativeGraphOfPairs (E.image (Prod.map σ σ)) where
  toEquiv := σ
  map_rel_iff' := by
    intro x y
    change (σ x≠σ y ∧ (σ x,σ y)∈E.image (Prod.map σ σ) ∧
      (σ y,σ x)∈E.image (Prod.map σ σ)) ↔ (x≠y ∧ (x,y)∈E ∧ (y,x)∈E)
    have hp (x y : I) : (σ x,σ y)∈E.image (Prod.map σ σ) ↔ (x,y)∈E := by
      constructor
      · intro h
        obtain ⟨⟨u,v⟩,hUV,h⟩ := mem_image.mp h
        have hu : u=x := σ.injective (congrArg Prod.fst h)
        have hv : v=y := σ.injective (congrArg Prod.snd h)
        rwa [hu,hv] at hUV
      · exact mem_image_of_mem (Prod.map σ σ)
    simp only [hp,ne_eq,Equiv.apply_eq_iff_eq]

def nativeSampleEquiv (S : Finset V) (d : V) (k : ℕ) (hS : S.card=k) : Fin k≃↥S := by
  let hLen : S.toList.length=k := (length_toList S).trans hS
  let e := nativeFinListEmbedding S.toList d (nodup_toList S) k hLen
  have he : (univ : Finset (Fin k)).map e=S := by
    rw [native_fin_list_embedding_image,toList_toFinset]
  let f : Fin k→↥S := fun i=>⟨e i,by rw [←he]; exact mem_map_of_mem e (mem_univ _)⟩
  refine Equiv.ofBijective f ⟨fun i j hij=>e.injective (congrArg Subtype.val hij),?_⟩
  intro x
  have hx : x.val∈(univ : Finset (Fin k)).map e := he.symm ▸ x.property
  obtain ⟨i,_,hi⟩ := mem_map.mp hx
  exact ⟨i,Subtype.ext hi⟩

omit [Fintype V] in
theorem native_sample_equiv_val (S : Finset V) (d : V) (k : ℕ) (hS : S.card=k) (i : Fin k) :
    (nativeSampleEquiv S d k hS i).val=S.toList.getD i.val d := rfl

def nativeOrdinalSampleGraphIso (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (d : V) (k : ℕ) (hS : S.card=k) :
    nativeGraphOfPairs (nativeOrdinalSamplePairs G k d S) ≃g G.induce (S:Set V) := by
  let e := nativeSampleEquiv S d k hS
  refine ⟨e,?_⟩
  intro x y
  change G.Adj (e x).val (e y).val ↔
    (x≠y ∧ (x,y)∈nativeOrdinalSamplePairs G k d S ∧ (y,x)∈nativeOrdinalSamplePairs G k d S)
  have hp (a b : Fin k) : (a,b)∈nativeOrdinalSamplePairs G k d S ↔ G.Adj (e a).val (e b).val := by
    unfold nativeOrdinalSamplePairs readEnumerationPairs literalInducedPairs
    change _ ↔ G.Adj (S.toList.getD a.val d) (S.toList.getD b.val d)
    have ha : S.toList.getD a.val d∈S := (e a).property
    have hb : S.toList.getD b.val d∈S := (e b).property
    simp only [mem_filter,mem_univ,true_and,mem_product,ha,hb,and_self]
  rw [hp,hp]
  constructor
  · intro h
    refine ⟨fun hxy=>G.loopless.irrefl _ (hxy ▸ h),h,G.symm.symm _ _ h⟩
  · exact fun h=>h.2.1

/-- Any score on abstract finite graphs invariant under graph isomorphism
may be evaluated directly on the physical retained slice. -/
theorem native_labelled_hole_intrinsic_graph_mean
    {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] (U : Finset W)
    (k : ℕ) (hk : k≤U.card) (d : W)
    (f : (I : Type)→SimpleGraph I→ℝ)
    (hInv : ∀ (I J : Type) (A : SimpleGraph I) (B : SimpleGraph J),A≃g B → f I A=f J B) :
    pathMean (nativeHostHoleLabelledLaw G U k hk d) (fun E=>f (Fin k) (nativeGraphOfPairs E))=
      sliceMean U k (fun S=>f (↥S) (G.induce (S:Set W))) := by
  rw [native_labelled_hole_isomorphic_score_mean _ _ _ _ _ _ (fun E σ=>
    (hInv _ _ _ _ (nativeGraphOfPairsRelabel E σ)).symm)]
  unfold sliceMean
  congr 1
  apply sum_congr rfl
  intro S hS
  exact hInv _ _ _ _ (nativeOrdinalSampleGraphIso G S d k (mem_powersetCard.mp hS).2)

#print axioms native_labelled_hole_as_unlabelled_slice_random_readout
#print axioms native_labelled_hole_intrinsic_graph_mean
end
end JSP960.CriticalQuery.FixedSample

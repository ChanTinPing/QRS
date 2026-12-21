module

public import CriticalQueryTrueResidualForestActualRosterERMaskedKernel
public import CriticalQueryActualLateNativeReferenceCyclicPin
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph Predictable Poissonization Reference
open scoped Classical
noncomputable section

def nativeRosterAcyclicRelabel {V W : Type*} [LinearOrder V] [LinearOrder W]
    (U : Finset V) (S : Finset W) (e : ↥U≃o↥S) :
    ↥(U.powersetCard 2)≃↥(S.powersetCard 2) :=
  ((forestTwoSubsetOrderedPair U).symm.trans (forestOrderedEdgeEquiv e)).trans
    (forestTwoSubsetOrderedPair S)

theorem native_roster_acyclic_relabel {V W : Type*} [LinearOrder V] [LinearOrder W]
    (U : Finset V) (S : Finset W) (e : ↥U≃o↥S) (z : ↥(S.powersetCard 2)→Bool) :
    (forestRosterBitGraph U (z ∘ nativeRosterAcyclicRelabel U S e)).IsAcyclic ↔
      (forestRosterBitGraph S z).IsAcyclic := by
  classical
  rw [forest_roster_bit_graph_exact,forest_roster_bit_graph_exact]
  let F := (univ : Finset (ForestCanonicalEdge ↥U)).filter
    (fun j=>z (nativeRosterAcyclicRelabel U S e (forestTwoSubsetOrderedPair U j))=true)
  let T := (univ : Finset (ForestCanonicalEdge ↥S)).filter
    (fun j=>z (forestTwoSubsetOrderedPair S j)=true)
  have h : (forestOrderedEdgeEquiv e).finsetCongr F=T := by
    ext j
    simp only [Equiv.finsetCongr_apply,mem_map,mem_filter,mem_univ,true_and,F,T]
    constructor
    · rintro ⟨k,hk,rfl⟩
      simpa [nativeRosterAcyclicRelabel] using hk
    · intro hj
      refine ⟨(forestOrderedEdgeEquiv e).symm j,?_,(forestOrderedEdgeEquiv e).apply_symm_apply j⟩
      simpa [nativeRosterAcyclicRelabel] using hj
  have hh := forest_relabel_isAcyclic _ _ (forestCanonicalGraphIso e F)
  change (forestGraphicGraph forestCanonicalLeft forestCanonicalRight F).IsAcyclic ↔
    (forestGraphicGraph forestCanonicalLeft forestCanonicalRight T).IsAcyclic
  rw [←h]
  exact hh

theorem native_roster_acyclic_event_reindex {V W : Type*} [LinearOrder V] [LinearOrder W]
    (U : Finset V) (S : Finset W) (e : ↥U≃o↥S) (q : ℝ) (h0 : 0≤q) (h1 : q≤1) :
    eventProb (bitField (E:=↥(U.powersetCard 2)) q h0 h1) (fun z=>(forestRosterBitGraph U z).IsAcyclic)=
      eventProb (bitField (E:=↥(S.powersetCard 2)) q h0 h1) (fun z=>(forestRosterBitGraph S z).IsAcyclic) := by
  have h := reference_bitfield_reindex (nativeRosterAcyclicRelabel U S e) q h0 h1
    (fun z=>(forestRosterBitGraph U z).IsAcyclic)
  rw [←h]
  congr 1
  funext z
  exact propext (native_roster_acyclic_relabel U S e z)

theorem native_ref_full_bits_acyclic_vs_roster (r : ℕ) (q : ℝ) (h0 : 0≤q) (h1 : q≤1) :
    eventProb (bitField (E:=Finset (Fin r)) q h0 h1)
      (fun z=>(referenceRosterGraph (univ : Finset (Fin r)) z).IsAcyclic)=
    eventProb (bitField (E:=↥((univ : Finset (Fin r)).powersetCard 2)) q h0 h1)
      (fun z=>(forestRosterBitGraph (univ : Finset (Fin r)) z).IsAcyclic) := by
  classical
  let U := (univ : Finset (Fin r))
  let A := fun z : ↥(U.powersetCard 2)→Bool=>(forestRosterBitGraph U z).IsAcyclic
  have hA (z : Finset (Fin r)→Bool) : (referenceRosterGraph U z).IsAcyclic↔A (fun e=>z e.val) := by
    let e : Fin r ≃ ↥U := ⟨fun x=>⟨x,mem_univ _⟩,Subtype.val,fun _=>rfl,fun _=>Subtype.ext rfl⟩
    let GG : referenceRosterGraph U z≃g forestRosterBitGraph U (fun x=>z x.val) :=
      {toEquiv := e
       map_rel_iff' := by
         intro a b
         simp only [forestRosterBitGraph,SimpleGraph.comap_adj]
         simp only [referenceRosterGraph,U,mem_univ,true_and]
         change (a≠b ∧ _ = true)↔(a≠b ∧ _ = true)
         by_cases h : a=b
         · simp [h]
         · have hM : ({a,b}:Finset (Fin r))∈U.powersetCard 2 := mem_powersetCard.mpr
             ⟨subset_univ _,by simp [h]⟩
           have he := native_extend_roster_matches_edge_bits U z _ hM
           refine and_congr_right (fun _=>iff_of_eq (congrArg (fun B=>B=true) ?_))
           convert he.symm using 4 }
    exact forest_relabel_isAcyclic _ _ GG
  have hh := eventProb_bit_split (U.powersetCard 2) q h0 h1 A (fun _=>True)
  dsimp only at hh
  rw [eventProb_true,mul_one] at hh
  change _=eventProb (bitField q h0 h1) A
  rw [←hh]
  apply congrArg (eventProb (bitField (E:=Finset (Fin r)) q h0 h1))
  funext z
  exact propext ((hA z).trans ⟨fun h=>⟨h,trivial⟩,And.left⟩)

#print axioms native_roster_acyclic_event_reindex
#print axioms native_ref_full_bits_acyclic_vs_roster
end
end JSP960.CriticalQuery.FixedSample


module

public import CriticalQuerySupercriticalOrdinalGraph
public import CriticalQuerySupercriticalCutoffFaithfulness
public import CriticalQuerySupercriticalObservedRows
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

def nativeOrdinalAllRootsPeel (s W H threshold depth : ℕ) (seed : Finset (ℕ×ℕ))
    (t : Path (IntegerAction W) H) : Prop :=
  let D := forestPlantedOrdinalFromTape s W H t
  ∀ a : Fin D.known,a.val<s→a∈nativeParallelPeel (nativeOrdinalPrefixGraph D seed) threshold (depth+1)

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 2200000 in
theorem native_seeded_literal_peel_event_recovers
    (R : Finset V) (roots : List V) (hRoots : roots.toFinset⊆R) (hND : roots.Nodup)
    (T W H : ℕ) (hW : R.card≤W+2) (x : Finset V→Bool) (d : V)
    (Z : Finset (Finset V)) (seed : Finset (ℕ×ℕ))
    (hZ : ∀ e∈Z,e.card=2 ∧ e⊆roots.toFinset)
    (hSeedIdx : ∀ e∈seed,e.1<roots.length∧e.2<roots.length)
    (hSeed : forestPlantedMapPairs roots d (symmetrizeOrderedPairs seed)=
      seededOrderedOf (Z.filter (fun e=>x e=true)))
    (hNo : ∀ e∈seededReferenceUnreadEdges R roots (seededReferenceCapGate T) H x Z,x e=false)
    (threshold depth : ℕ)
    (hFound : (seededReferenceState R roots (seededReferenceCapGate T) x H).found.card≤T)
    (hBall : (nativePeelBall (referenceRosterGraph R x) depth roots.toFinset).card≤H) :
    let O := seededReferenceCountStep R roots (seededReferenceCapGate T) W
    (∀ u∈roots.toFinset,u∈nativeParallelPeel (referenceRosterGraph R x) threshold (depth+1)) ↔
      nativeOrdinalAllRootsPeel roots.length W H threshold depth seed (referenceGraphReportPath O H 0 x) := by
  intro O
  let g := seededReferenceCapGate (V:=V) T
  let st := seededReferenceState R roots g x H
  let S := st.found
  let t := referenceGraphReportPath O H 0 x
  let D := forestPlantedOrdinalFromTape roots.length W H t
  let G := referenceRosterGraph R x
  let G' := referenceRosterGraph S x
  let K := nativeOrdinalPrefixGraph D seed
  obtain ⟨f,hImg,hMap,hAdj⟩ :=
    native_seeded_ordinal_prefix_embedding R roots hRoots hND T W H hW x d Z seed hZ hSeedIdx hSeed hNo
  change Fin D.known↪V at f
  change f '' Set.univ=(S:Set V) at hImg
  change ∀ a b,K.Adj a b↔G'.Adj (f a) (f b) at hAdj
  have hFull (a : Fin D.known) (y : V) (h : G'.Adj (f a) y) : ∃ b,f b=y := by
    have hy : y∈(S:Set V) := h.2.1
    rw [←hImg] at hy
    obtain ⟨b,_,hb⟩ := hy
    exact ⟨b,hb⟩
  have hProc : nativePeelBall G depth roots.toFinset⊆st.processed := by
    change nativePeelBall G depth roots.toFinset⊆(seededReferenceState R roots g x H).processed
    rw [native_seeded_cap_no_overflow_state R roots T x H hFound]
    exact native_seeded_small_ball_processed R roots hRoots hND x depth H hBall
  have ht := seededReferenceState_clean R roots hRoots hND g x H
  have hRows (u : V) (hu : u∈nativePeelBall G depth roots.toFinset) (v : V) :
      G.Adj u v↔G'.Adj u v := by
    constructor
    · intro h
      have hp := hProc hu
      exact ⟨ht.procSub hp,native_seeded_processed_forward R roots g H x u v hp h.2.1
        h.2.2.1 h.2.2.2,h.2.2.1,h.2.2.2⟩
    · intro h
      exact ⟨ht.found h.1,ht.found h.2.1,h.2.2.1,h.2.2.2⟩
  let L := seededReferenceDiscovery R roots g x H
  obtain ⟨_,hF,_,B,hB⟩ := seeded_reference_discovery_invariant R roots hRoots hND g x H
  have hL : L=roots++B := hB.symm
  have hN : roots.length≤D.known := by
    have hD : D=nativePGWFrame roots.length W (referenceGraphHistory O H x) :=
      seeded_reference_frame_from_graph_tape W roots.length O H x
    obtain ⟨hLn,_,_,_⟩ := seeded_reference_ordinal_parent_decode R roots hRoots hND T W hW x H d
    have hLn' : D.known=L.length := (congrArg ForestPlantedOrdinalFrame.known hD).trans hLn
    rw [hLn',hL,List.length_append]
    exact Nat.le_add_right _ _
  have hRootsMap (a : Fin D.known) (ha : a.val<roots.length) :
      f a=roots[a.val] := by
    change ∀ a : Fin D.known,f a=L.getD a.val d at hMap
    rw [hMap a,hL,List.getD_eq_getElem?_getD,List.getElem?_append_left ha,List.getElem?_eq_getElem ha,Option.getD_some]
  have hRootEvent (a : Fin D.known) (ha : a.val<roots.length) :
      a∈nativeParallelPeel K threshold (depth+1)↔f a∈nativeParallelPeel G threshold (depth+1) :=
    (native_peel_rooted_survival_embedded K G' f hAdj hFull threshold depth a).trans
      ((native_peel_vertex_survival_congr_ball G G' threshold depth _ (f a)
          (by rw [hRootsMap a ha]; exact List.mem_toFinset.mpr (List.getElem_mem ha))
          hRows).symm)
  change (∀ u∈roots.toFinset,u∈nativeParallelPeel G threshold (depth+1))↔
    (∀ a : Fin D.known,a.val<roots.length→a∈nativeParallelPeel K threshold (depth+1))
  constructor
  · intro h a ha
    exact (hRootEvent a ha).mpr (h _ (by rw [hRootsMap a ha]; exact List.mem_toFinset.mpr (List.getElem_mem ha)))
  · intro h u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
    let a : Fin D.known := ⟨j,hj.trans_le hN⟩
    have hm := (hRootEvent a hj).mp (h a hj)
    rwa [hRootsMap a hj] at hm

#print axioms native_seeded_literal_peel_event_recovers
end
end JSP960.CriticalQuery.FixedSample


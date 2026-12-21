module

public import CriticalQueryActualLateNativeCyclicKeyFromEager
@[expose] public section

/-! Classification fibre for the exact cyclic key. Fixing the footprint
means fixing its interior adjacency and all zero cross edges, and
imposing only 'no selected ring' on the remainder. In particular there
is no test of the imported forest's tree shape. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeGraphCoreReach (G : SimpleGraph V) (K : Finset ℕ) (x : V) : Prop :=
  ∃ C∈forestCoreCatalogLengths G K,∃ y∈C,G.Reachable y x

omit [Fintype V] [DecidableEq V] in
theorem native_walk_transfer_on_closed {X : Type*} (G H : SimpleGraph X) (D : Set X)
    (hd : ∀ x∈D,∀ y,G.Adj x y→y∈D)
    (he : ∀ x∈D,∀ y∈D,G.Adj x y→H.Adj x y)
    {x y : X} (p : G.Walk x y) (hx : x∈D) : H.Reachable x y := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons x z y h p ih =>
    have hz := hd x hx z h
    exact (he x hx z hz h).reachable.trans (ih hz)

omit [Fintype V] in
theorem native_chordless_support_of_edges_agree (G H : SimpleGraph V) (D C : Finset V)
    (hC : C⊆D) (h : ∀ x∈D,∀ y∈D,G.Adj x y↔H.Adj x y) :
    forestChordlessCycleSupport G C↔forestChordlessCycleSupport H C := by
  have aux (G H : SimpleGraph V) (h : ∀ x∈D,∀ y∈D,G.Adj x y↔H.Adj x y) :
      forestChordlessCycleSupport G C→forestChordlessCycleSupport H C := by
    rintro ⟨m,hm,e,hA,hCh,he⟩
    have hmD (i : Fin (m+1)) : e i∈D := hC (he ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    exact ⟨m,hm,e,fun i=>(h _ (hmD _) _ (hmD _)).mp (hA i),
      fun i j a=>hCh i j ((h _ (hmD _) _ (hmD _)).mpr a),he⟩
  exact ⟨aux G H h,aux H G (fun x hx y hy=>(h x hx y hy).symm)⟩

theorem native_core_reach_restricts_to_closed_side (G : SimpleGraph V) (K : Finset ℕ)
    (S : Finset V) (hS : ∀ x∈S,∀ y,G.Adj x y→y∈S) (x : V) (hx : x∈S) :
    nativeGraphCoreReach G K x ↔
      ∃ C∈forestCoreCatalogLengths G K,C⊆S ∧ ∃ y∈C,G.Reachable y x := by
  constructor
  · rintro ⟨C,hC,y,hy,hR⟩
    have hyS : y∈S := native_reachable_stays_closed G (S:Set V) hS hR.symm hx
    have hSub := forest_chordless_support_closed_split G C S (univ\S)
      (mem_filter.mp hC).2.2
      (by intro a _; simp)
      (fun a ha b hb hAb=>(mem_sdiff.mp hb).2 (hS a ha b hAb))
    exact ⟨C,hC,hSub.resolve_right (fun h=>(mem_sdiff.mp (h hy)).2 hyS),y,hy,hR⟩
  · rintro ⟨C,hC,_,y,hy,hR⟩
    exact ⟨C,hC,y,hy,hR⟩

set_option maxHeartbeats 2400000 in
theorem native_catalog_reach_closed_replacement (G H : SimpleGraph V) (K : Finset ℕ) (D : Finset V)
    (hClosedG : ∀ x∈D,∀ y,G.Adj x y→y∈D)
    (hClosedH : ∀ x∈D,∀ y,H.Adj x y→y∈D)
    (hAgree : ∀ x∈D,∀ y∈D,G.Adj x y↔H.Adj x y)
    (hPrior : ∀ x,nativeGraphCoreReach G K x ↔ x∈D) :
    (∀ x,nativeGraphCoreReach H K x ↔ x∈D) ↔
    (∀ C∈forestCoreCatalogLengths H K,¬C⊆univ\D) := by
  constructor
  · intro h C hC hCD
    obtain ⟨m,hm,e,_,_,he⟩ := (mem_filter.mp hC).2.2
    have hx : e 0∈C := he ▸ mem_image.mpr ⟨0,mem_univ _,rfl⟩
    exact (mem_sdiff.mp (hCD hx)).2 ((h _).mp ⟨C,hC,e 0,hx,Reachable.rfl⟩)
  · intro hNo x
    by_cases hx : x∈D
    · refine iff_of_true ?_ hx
      have h := (native_core_reach_restricts_to_closed_side G K D hClosedG x hx).mp ((hPrior x).mpr hx)
      obtain ⟨C,hC,hSub,y,hy,⟨p⟩⟩ := h
      have hCh := (native_chordless_support_of_edges_agree G H D C hSub hAgree).mp (mem_filter.mp hC).2.2
      have hCat : C∈forestCoreCatalogLengths H K := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hC).2.1,hCh⟩
      exact ⟨C,hCat,y,hy,native_walk_transfer_on_closed G H (D:Set V) hClosedG
        (fun a ha b hb hA=>(hAgree a ha b hb).mp hA) p (hSub hy)⟩
    · refine iff_of_false ?_ hx
      have hD : ∀ a∈(univ : Finset V)\D,∀ b,H.Adj a b→b∈univ\D := by
        intro a ha b hA
        exact mem_sdiff.mpr ⟨mem_univ _,fun hb=>(mem_sdiff.mp ha).2 (hClosedH b hb a hA.symm)⟩
      intro h
      obtain ⟨C,hC,hSub,y,hy,hR⟩ :=
        (native_core_reach_restricts_to_closed_side H K _ hD x (mem_sdiff.mpr ⟨mem_univ _,hx⟩)).mp h
      exact hNo C hC hSub

set_option maxHeartbeats 2300000 in
theorem native_labelled_cyclic_key_fibre_characterization (r : ℕ) (K : Finset ℕ)
    (E F : Finset (Fin r×Fin r)) (hE : nativePairsWellFormed E) (hF : nativePairsWellFormed F) :
    let C := nativeLabelledCycleKey r K E
    nativeLabelledCycleKey r K F=C ↔
      NativeCycleBlockClosed r C F ∧
      ∀ D∈forestCoreCatalogLengths (nativeGraphOfPairs F) K,¬D⊆univ\C.1 := by
  classical
  intro C
  have hEC := native_labelled_cycle_key_closed r K E hE
  have hClose (E₁ : Finset (Fin r×Fin r)) (hA : NativeCycleBlockClosed r C E₁) :
      ∀ x∈C.1,∀ y,(nativeGraphOfPairs E₁).Adj x y→y∈C.1 := by
    intro x hx y hy
    exact (hA.2.1 _ (hA.2.2 (x,y) hy.2.1 (Or.inl hx))).2
  have hAgree (hFC : NativeCycleBlockClosed r C F) :
      ∀ x∈C.1,∀ y∈C.1,(nativeGraphOfPairs E).Adj x y↔(nativeGraphOfPairs F).Adj x y := by
    intro x hx y hy
    constructor
    · intro h
      exact ⟨h.1,hFC.1 (hEC.2.2 (x,y) h.2.1 (Or.inl hx)),
        hFC.1 (hEC.2.2 (y,x) h.2.2 (Or.inl hy))⟩
    · intro h
      exact ⟨h.1,hEC.1 (hFC.2.2 (x,y) h.2.1 (Or.inl hx)),
        hEC.1 (hFC.2.2 (y,x) h.2.2 (Or.inl hy))⟩
  have hPrior (x : Fin r) : nativeGraphCoreReach (nativeGraphOfPairs E) K x↔x∈C.1 := by
    change _↔x∈nativeReachFromCatalog r K E
    exact ⟨fun h=>mem_filter.mpr ⟨mem_univ _,h⟩,fun h=>(mem_filter.mp h).2⟩
  have hNew (x : Fin r) :
      nativeGraphCoreReach (nativeGraphOfPairs F) K x↔x∈(nativeLabelledCycleKey r K F).1 := by
    change _↔x∈nativeReachFromCatalog r K F
    exact ⟨fun h=>mem_filter.mpr ⟨mem_univ _,h⟩,fun h=>(mem_filter.mp h).2⟩
  constructor
  · intro h
    have hC : NativeCycleBlockClosed r C F := h ▸ native_labelled_cycle_key_closed r K F hF
    refine ⟨hC,(native_catalog_reach_closed_replacement _ _ K C.1 (hClose E hEC)
      (hClose F hC) (hAgree hC) hPrior).mp ?_⟩
    intro x
    simpa only [h] using hNew x
  · rintro ⟨hC,hNo⟩
    have h := (native_catalog_reach_closed_replacement _ _ K C.1 (hClose E hEC)
      (hClose F hC) (hAgree hC) hPrior).mpr hNo
    have hr : (nativeLabelledCycleKey r K F).1=C.1 := by
      ext x
      exact (hNew x).symm.trans (h x)
    apply Prod.ext hr
    ext e
    change e∈F.filter (fun a=>a.1∈(nativeLabelledCycleKey r K F).1∧a.2∈(nativeLabelledCycleKey r K F).1)↔e∈C.2
    rw [hr,mem_filter]
    exact ⟨fun he=>hC.2.2 e he.1 (Or.inl he.2.1),fun he=>⟨hC.1 he,hC.2.1 _ he⟩⟩

#print axioms native_catalog_reach_closed_replacement
#print axioms native_labelled_cyclic_key_fibre_characterization
end
end JSP960.CriticalQuery.FixedSample


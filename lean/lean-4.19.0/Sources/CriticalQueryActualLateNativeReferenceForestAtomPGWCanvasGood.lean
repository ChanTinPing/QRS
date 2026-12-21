module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWReach
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable SimpleGraph
open scoped Classical
noncomputable section

theorem native_pgw_finiteOrdinalPairs_card_exact (r : ℕ) (U : Finset (ℕ×ℕ))
    (hU : ∀ e∈U,e.1<r∧e.2<r) :
    (finiteOrdinalPairs r U).card=U.card := by
  have hh := finite_ordinal_pairs_exact_image r U (fun x : ℕ=>x) hU
  have hInj : Function.Injective (Prod.map (fun i : Fin r=>i.val) (fun i : Fin r=>i.val)) := by
    intro ab cd he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  have hL := card_image_of_injective (finiteOrdinalPairs r U) hInj
  have hR : U.image (Prod.map (fun x : ℕ=>x) (fun x : ℕ=>x))=U := by
    have he : Prod.map (fun x : ℕ=>x) (fun x : ℕ=>x) = id := by funext e; rfl
    rw [he,image_id]
  rw [hR] at hh
  rw [←hL]
  exact congrArg Finset.card hh

theorem native_pgw_lift_decoration_exact (r : ℕ) (ls : List ℕ) (D : ForestPlantedOrdinalFrame)
    (hr : D.known≤r) (hD : ForestPlantedOrdinalParentGood ls.sum D) :
    (forestPlantedDecoratedOrdinalPairs (nativeCyclicCanonicalSeedPairs 0 ls) D).image
      (Prod.map (Fin.castLE hr) (Fin.castLE hr)) =
      finiteOrdinalPairs r (nativePGWDecoratedNatPairs ls D) := by
  ext ⟨a,b⟩
  change (a,b)∈(finiteOrdinalPairs D.known (nativePGWDecoratedNatPairs ls D)).image _ ↔ _
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hm,he⟩ := mem_image.mp h
    have hx : x.val=a.val := congrArg (fun p : Fin r×Fin r=>p.1.val) he
    have hy : y.val=b.val := congrArg (fun p : Fin r×Fin r=>p.2.val) he
    have hx' : (x.val,y.val)∈nativePGWDecoratedNatPairs ls D := (mem_filter.mp hm).2
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [hx,hy] using hx'⟩
  · intro h
    have hn : (a.val,b.val)∈nativePGWDecoratedNatPairs ls D := (mem_filter.mp h).2
    obtain ⟨ha,hb⟩ := native_pgw_decorated_bounds ls D hD a.val b.val hn
    refine mem_image.mpr ⟨(⟨a.val,ha⟩,⟨b.val,hb⟩),mem_filter.mpr ⟨mem_univ _,hn⟩,?_⟩
    exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)

theorem native_pgw_finite_key_good (r : ℕ) (K : Finset ℕ) (ls : List ℕ) (D : ForestPlantedOrdinalFrame)
    (hr : D.known≤r) (hls : ∀ l∈ls,4≤l ∧ l∈K) (hD : ForestPlantedOrdinalParentGood ls.sum D)
    (hP : NativePGWUniqueParents ls.sum D) :
    let E := finiteOrdinalPairs r (nativePGWDecoratedNatPairs ls D)
    let C := nativeCycleKeyFromPairs r E
    NativePGWGoodKey K C ∧ C.1.card=D.known := by
  intro E C
  let U := nativePGWDecoratedNatPairs ls D
  have hls3 : ∀ l∈ls,3≤l := fun l h=>by have hh := (hls l h).1; omega
  have hU : nativePairsWellFormed U := native_pgw_decorated_wellformed ls D hls3 hD
  have hBound (a b : Fin r) (h : (a,b)∈E) : a.val<D.known ∧ b.val<D.known :=
    native_pgw_decorated_bounds ls D hD _ _ (mem_filter.mp h).2
  have hTyped : nativePairsWellFormed E := by
    intro a b h
    obtain ⟨hn,hs⟩ := hU a.val b.val (mem_filter.mp h).2
    exact ⟨fun h=>hn (congrArg Fin.val h),mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have hTF : NoTriangle (nativeGraphOfPairs E) := by
    have hh := native_pgw_decorated_no_triangle ls D (fun l hl=>(hls l hl).1) hD hP
    intro a b c h1 h2 h3
    have hAdj (x y : Fin r) (h : (nativeGraphOfPairs E).Adj x y) : (nativeGraphOfPairs U).Adj x.val y.val := by
      have hm := (native_pgw_typed_pairs_graph_adj U hU x y).mp h
      obtain ⟨hn,hs⟩ := hU _ _ hm
      exact ⟨hn,hm,hs⟩
    exact hh a.val b.val c.val (hAdj a b h1) (hAdj a c h2) (hAdj b c h3)
  have hEdge : (nativeLabelledCycleKey r K E).2=E := by
    unfold nativeLabelledCycleKey
    apply filter_eq_self.mpr
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := hBound _ _ h
    exact ⟨native_pgw_labelled_reach r K ls D hr hls hD hP a ha,
      native_pgw_labelled_reach r K ls D hr hls hD hP b hb⟩
  have hKey : nativeLabelledCycleKey r K E=C := by
    have hh := native_cycle_key_vertices_exact r K E
    rw [hEdge] at hh
    exact hh.symm
  have hC : C.1=univ.image (Fin.castLE hr) := by
    ext a
    constructor
    · intro h
      obtain ⟨e,he,he'⟩ := mem_image.mp h
      obtain ⟨ha,_⟩ := hBound e.1 e.2 he
      refine mem_image.mpr ⟨⟨e.1.val,ha⟩,mem_univ _,?_⟩
      exact Fin.ext (congrArg Fin.val he')
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [←hKey]
      exact native_pgw_labelled_reach r K ls D hr hls hD hP _ i.isLt
  have hNC : C.1.card=D.known := by
    have hInj : Function.Injective (Fin.castLE hr) := fun x y h=>Fin.ext (congrArg (fun z : Fin r=>z.val) h)
    rw [hC,card_image_of_injective _ hInj,card_univ,Fintype.card_fin]
  refine ⟨⟨hTyped,hTF,hKey,?_⟩,hNC⟩
  change E.card=2*C.1.card
  rw [hNC,native_pgw_finiteOrdinalPairs_card_exact r U]
  · exact native_pgw_decorated_raw_card ls D hls3 hD
  · rintro ⟨x,y⟩ h
    have hh := native_pgw_decorated_bounds ls D hD x y h
    exact ⟨hh.1.trans_le hr,hh.2.trans_le hr⟩

#print axioms native_pgw_finite_key_good
end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWGeometry
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable SimpleGraph
open scoped Classical
noncomputable section

theorem native_pgw_seed_list_block (ls : List ℕ) (a : ℕ) (ha : a<ls.sum) :
    ∃ pre l post, ls=pre++l::post ∧ pre.sum≤a ∧ a<pre.sum+l := by
  induction ls generalizing a with
  | nil => simp at ha
  | cons l ls ih =>
    by_cases h : a<l
    · exact ⟨[],l,ls,rfl,by simp,by simpa using h⟩
    · have h' : a-l<ls.sum := by simp only [List.sum_cons] at ha; omega
      obtain ⟨p,x,t,hL,h1,h2⟩ := ih (a-l) h'
      refine ⟨l::p,x,t,by simp only [List.cons_append,List.cons.injEq,true_and]; exact hL,?_,?_⟩
      · simp only [List.sum_cons]; omega
      · simp only [List.sum_cons]; omega

theorem native_pgw_typed_pairs_graph_adj {r : ℕ} (U : Finset (ℕ×ℕ))
    (hU : nativePairsWellFormed U) (a b : Fin r) :
    (nativeGraphOfPairs (finiteOrdinalPairs r U)).Adj a b ↔ (a.val,b.val)∈U := by
  change (a≠b ∧ _∧_) ↔ _
  simp only [finiteOrdinalPairs,mem_filter,mem_univ,true_and]
  exact ⟨fun h=>h.2.1,fun h=>⟨fun h' => (hU _ _ h).1 (congrArg Fin.val h'),h,(hU _ _ h).2⟩⟩

theorem native_pgw_labelled_reach (r : ℕ) (K : Finset ℕ) (ls : List ℕ) (D : ForestPlantedOrdinalFrame)
    (hr : D.known≤r) (hls : ∀ l∈ls,4≤l ∧ l∈K) (hD : ForestPlantedOrdinalParentGood ls.sum D)
    (hP : NativePGWUniqueParents ls.sum D) (a : Fin r) (ha : a.val<D.known) :
    a∈nativeReachFromCatalog r K (finiteOrdinalPairs r (nativePGWDecoratedNatPairs ls D)) := by
  let U := nativePGWDecoratedNatPairs ls D
  let E := finiteOrdinalPairs r U
  let G := nativeGraphOfPairs E
  have hU := native_pgw_decorated_wellformed ls D (fun l hl=>by have hh := (hls l hl).1; omega) hD
  have hAdj (i j : Fin r) : G.Adj i j↔(i.val,j.val)∈U := native_pgw_typed_pairs_graph_adj U hU i j
  change a∈nativeReachFromCatalog r K E
  have hRoots (x : Fin r) (hx : x.val<ls.sum) : x∈nativeReachFromCatalog r K E := by
    obtain ⟨pre,l,post,he,hx0,hx1⟩ := native_pgw_seed_list_block ls x.val hx
    have hl : l∈ls := by rw [he]; simp
    obtain ⟨h4,hK⟩ := hls l hl
    have hFit : pre.sum+l≤ls.sum := by rw [he,List.sum_append,List.sum_cons]; omega
    cases l with
    | zero => omega
    | succ m =>
      let e : Fin (m+1)↪Fin r := ⟨fun i=>⟨pre.sum+i.val,by have hi := i.isLt; have hs := hD.1; omega⟩,
        fun i j hij=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))⟩
      have hE (i j : Fin (m+1)) : G.Adj (e i) (e j) ↔
          (pre.sum+i.val,pre.sum+j.val)∈nativePGWRingBlock pre.sum (m+1) := by
        rw [hAdj]
        change (pre.sum+i.val,pre.sum+j.val)∈nativePGWDecoratedNatPairs ls D ↔ _
        have hi := i.isLt
        have hj := j.isLt
        exact (native_pgw_decorated_seed_tests ls D hD (pre.sum+i.val) (pre.sum+j.val) (by omega) (by omega)).trans
          (native_pgw_seed_ring_inside 0 ls pre.sum (m+1) post pre he (by simp) (pre.sum+i.val) (pre.sum+j.val) (by omega) (by omega) (by omega) (by omega))
      let C := univ.image e
      have hCC : C∈forestCoreCatalogLengths G K := by
        have hC : C.card=m+1 := by unfold C; rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
        exact mem_filter.mpr ⟨mem_univ _,hC ▸ hK,native_pgw_ring_chordless G pre.sum m (by omega) e hE⟩
      have hX : x∈C := by
        refine mem_image.mpr ⟨⟨x.val-pre.sum,by omega⟩,mem_univ _,?_⟩
        apply Fin.ext
        change pre.sum+(x.val-pre.sum)=x.val
        omega
      exact mem_filter.mpr ⟨mem_univ _,C,hCC,x,hX,Reachable.rfl⟩
  have hAll (v : ℕ) : ∀ x : Fin r,x.val=v→x.val<D.known→x∈nativeReachFromCatalog r K E := by
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro x hv hx
      by_cases hl : x.val<ls.sum
      · exact hRoots x hl
      · obtain ⟨u,hu,_⟩ := hP x.val (le_of_not_gt hl) hx
        have hlt := (hD.2.2 _ hu).1
        let b : Fin r := ⟨u,by omega⟩
        have hb := ih u (by omega) b rfl (by change u<D.known; omega)
        have hEdge : G.Adj b x := (hAdj b x).mpr
          ((native_pgw_decorated_parent_tests ls D hD u x.val hlt (le_of_not_gt hl)).mpr hu)
        obtain ⟨C,hC,y,hy,hReach⟩ := (mem_filter.mp hb).2
        exact mem_filter.mpr ⟨mem_univ _,C,hC,y,hy,hReach.trans hEdge.reachable⟩
  exact hAll a.val a rfl ha

#print axioms native_pgw_labelled_reach
end
end JSP960.CriticalQuery.FixedSample

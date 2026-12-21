module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWRecognizeExact
public import CriticalQueryActualLateNativeReferenceForestAtomPGWLegalKey
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable SimpleGraph
open scoped Classical
noncomputable section

def nativePGWInterval (r o l : ℕ) : Finset (Fin r) :=
  univ.filter (fun a=>o≤a.val ∧ a.val<o+l)

def nativePGWSeedSupports (r o : ℕ) : List ℕ→Finset (Finset (Fin r))
  | []=>∅
  | l::ls=>insert (nativePGWInterval r o l) (nativePGWSeedSupports r (o+l) ls)

theorem native_pgw_interval_card (r o l : ℕ) (h : o+l≤r) :
    (nativePGWInterval r o l).card=l := by
  let e : Fin l↪Fin r := ⟨fun i=>⟨o+i.val,by have hi := i.isLt; omega⟩,
    fun x y hh=>Fin.ext (Nat.add_left_cancel (congrArg (fun z : Fin r=>z.val) hh))⟩
  have he : nativePGWInterval r o l=univ.image e := by
    ext x
    simp only [nativePGWInterval,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hx
      refine ⟨⟨x.val-o,by omega⟩,Fin.ext ?_⟩
      change o+(x.val-o)=x.val
      omega
    · rintro ⟨i,rfl⟩
      change o≤o+i.val ∧ o+i.val<o+l
      have hi := i.isLt
      omega
  rw [he,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]

theorem native_pgw_seed_support_mem (r o : ℕ) (ls : List ℕ) (C : Finset (Fin r)) :
    C∈nativePGWSeedSupports r o ls ↔
      ∃ p l q,ls=p++l::q ∧ C=nativePGWInterval r (o+p.sum) l := by
  induction ls generalizing o with
  | nil => simp [nativePGWSeedSupports]
  | cons l ls ih =>
    rw [nativePGWSeedSupports,mem_insert,ih]
    constructor
    · rintro (h|⟨p,j,q,he,hc⟩)
      · exact ⟨[],l,ls,rfl,by simpa using h⟩
      · refine ⟨l::p,j,q,by simp [he],?_⟩
        simpa [List.sum_cons,Nat.add_assoc] using hc
    · rintro ⟨p,j,q,he,hc⟩
      cases p with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at he
        left
        simpa [←he.1] using hc
      | cons a p =>
        simp only [List.cons_append,List.cons.injEq] at he
        right
        exact ⟨p,j,q,he.2,by simpa [List.sum_cons,Nat.add_assoc,he.1] using hc⟩

theorem native_pgw_seed_support_histogram (r o : ℕ) (ls : List ℕ) (hFit : o+ls.sum≤r)
    (hls : ∀ l∈ls,0<l) (j : ℕ) :
    ((nativePGWSeedSupports r o ls).filter (fun C=>C.card=j)).card=ls.count j := by
  induction ls generalizing o with
  | nil => simp [nativePGWSeedSupports]
  | cons l ls ih =>
    have hl := hls l (by simp)
    have hf : o+l≤r := by simp only [List.sum_cons] at hFit; omega
    have htail : o+l+ls.sum≤r := by simp only [List.sum_cons] at hFit; omega
    have hNot : nativePGWInterval r o l∉nativePGWSeedSupports r (o+l) ls := by
      intro h
      obtain ⟨p,b,q,he,hc⟩ := (native_pgw_seed_support_mem _ _ _ _).mp h
      let a : Fin r := ⟨o,by omega⟩
      have hh : a∈nativePGWInterval r o l := by
        apply mem_filter.mpr
        exact ⟨mem_univ _,le_rfl,by change o<o+l; omega⟩
      rw [hc] at hh
      have hbad := (mem_filter.mp hh).2.1
      change o+l+p.sum≤o at hbad
      omega
    have hCard := native_pgw_interval_card r o l hf
    have hTail := ih (o+l) htail (fun b hb=>hls b (by simp [hb]))
    rw [nativePGWSeedSupports,filter_insert]
    by_cases hj : l=j
    · have hg : nativePGWInterval r o l∉(nativePGWSeedSupports r (o+l) ls).filter (fun C=>C.card=j) :=
        fun h=>hNot (mem_filter.mp h).1
      rw [if_pos (hCard.trans hj),card_insert_of_not_mem hg,hTail]
      simp [hj,List.count_cons,Nat.add_comm]
    · rw [if_neg (fun h=>hj (hCard.symm.trans h)),hTail]
      simp [hj,List.count_cons]

theorem native_pgw_exact_catalog_supports (r : ℕ) (K : Finset ℕ) (ls : List ℕ)
    (D : ForestPlantedOrdinalFrame) (hr : D.known≤r)
    (hls : ∀ l∈ls,4≤l ∧ l∈K) (hD : ForestPlantedOrdinalParentGood ls.sum D)
    (hU : NativePGWUniqueParents ls.sum D) :
    forestCoreCatalogLengths (nativeGraphOfPairs (finiteOrdinalPairs r (nativePGWDecoratedNatPairs ls D))) K =
      nativePGWSeedSupports r 0 ls := by
  let U := nativePGWDecoratedNatPairs ls D
  let G := nativeGraphOfPairs (finiteOrdinalPairs r U)
  have hW := native_pgw_decorated_wellformed ls D (fun l hl=>by have h := (hls l hl).1; omega) hD
  have hAdj := native_pgw_typed_pairs_graph_adj (r:=r) U hW
  change forestCoreCatalogLengths G K=nativePGWSeedSupports r 0 ls
  ext C
  rw [native_pgw_seed_support_mem]
  constructor
  · intro hC
    obtain ⟨m,hm,e,hCycle,_,hEq⟩ := (mem_filter.mp hC).2.2
    cases m with
    | zero => omega
    | succ m =>
      let f : Fin (m+2)↪ℕ := ⟨fun i=>(e i).val,fun a b hh=>e.injective (Fin.ext hh)⟩
      have he (i : Fin (m+2)) : (f i,f (i+1))∈U := (hAdj (e i) (e (i+1))).mp (hCycle i)
      obtain ⟨p,l,q,hL,hB⟩ := native_pgw_observed_cycle_exact_seed ls D (fun j hj=>(hls j hj).1)
        hD hU m hm f he
      refine ⟨p,l,q,hL,?_⟩
      ext x
      rw [←hEq]
      simp only [nativePGWInterval,Nat.zero_add,mem_filter,mem_univ,true_and]
      have hVal : x∈univ.image e ↔ x.val∈univ.image f := by
        constructor
        · rintro hx
          obtain ⟨i,_,rfl⟩ := mem_image.mp hx
          exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
        · intro hx
          obtain ⟨i,_,he⟩ := mem_image.mp hx
          exact mem_image.mpr ⟨i,mem_univ _,Fin.ext he⟩
      rw [hVal,hB]
      constructor
      · intro hx
        obtain ⟨i,hi,he⟩ := mem_image.mp hx
        have hij := mem_range.mp hi
        omega
      · intro hx
        exact mem_image.mpr ⟨x.val-p.sum,mem_range.mpr (by omega),by omega⟩
  · rintro ⟨p,l,q,he,rfl⟩
    have hl : l∈ls := by rw [he]; simp
    obtain ⟨h4,hK⟩ := hls l hl
    have hFit : p.sum+l≤r := by
      have h := hD.1.trans hr
      rw [he,List.sum_append,List.sum_cons] at h
      omega
    cases l with
    | zero => omega
    | succ m =>
      let e : Fin (m+1)↪Fin r := ⟨fun i=>⟨p.sum+i.val,by have hi := i.isLt; omega⟩,
        fun i j hij=>Fin.ext (Nat.add_left_cancel (congrArg (fun z : Fin r=>z.val) hij))⟩
      have hE (i j : Fin (m+1)) : G.Adj (e i) (e j) ↔
          (p.sum+i.val,p.sum+j.val)∈nativePGWRingBlock p.sum (m+1) := by
        rw [hAdj]
        change (p.sum+i.val,p.sum+j.val)∈nativePGWDecoratedNatPairs ls D ↔ _
        have hB : p.sum+(m+1)≤ls.sum := by rw [he,List.sum_append,List.sum_cons]; omega
        have hi := i.isLt
        have hj := j.isLt
        exact (native_pgw_decorated_seed_tests ls D hD (p.sum+i.val) (p.sum+j.val) (by omega) (by omega)).trans
          (native_pgw_seed_ring_inside 0 ls p.sum (m+1) q p he (by simp) _ _ (by omega) (by omega) (by omega) (by omega))
      have hEq : nativePGWInterval r (0+p.sum) (m+1)=univ.image e := by
        ext x
        simp only [nativePGWInterval,Nat.zero_add,mem_filter,mem_univ,true_and,mem_image]
        constructor
        · intro hx
          exact ⟨⟨x.val-p.sum,by omega⟩,Fin.ext (by change p.sum+(x.val-p.sum)=x.val; omega)⟩
        · rintro ⟨i,rfl⟩
          change p.sum≤p.sum+i.val ∧ p.sum+i.val<p.sum+(m+1)
          have hi := i.isLt
          omega
      refine mem_filter.mpr ⟨mem_univ _,?_,hEq ▸ ?_⟩
      · rw [Nat.zero_add,native_pgw_interval_card r p.sum (m+1) hFit]
        exact hK
      · exact native_pgw_ring_chordless G p.sum m (by omega) e hE

#print axioms native_pgw_exact_catalog_supports
end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryActualLateNativeCyclicPGWTraceRows
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section

theorem native_pgw_fold_count_counters (D : ForestPlantedOrdinalFrame) (ts : List (Option ℕ)) :
    let Z := ts.foldl ForestPlantedOrdinalFrame.step D
    Z.processed=D.processed+(nativePgwCountLetters ts).length ∧
    Z.known=D.known+(nativePgwCountLetters ts).sum := by
  induction ts generalizing D with
  | nil => simp [nativePgwCountLetters]
  | cons a ts ih =>
    cases a with
    | none => exact ih D
    | some a =>
      have hh := ih (D.step (some a))
      constructor
      · change (ts.foldl ForestPlantedOrdinalFrame.step (D.step (some a))).processed=
          D.processed+((nativePgwCountLetters ts).length+1)
        have he := hh.1
        change _=D.processed+1+(nativePgwCountLetters ts).length at he
        omega
      · change (ts.foldl ForestPlantedOrdinalFrame.step (D.step (some a))).known=
          D.known+(a+(nativePgwCountLetters ts).sum)
        have he := hh.2
        change _=D.known+a+(nativePgwCountLetters ts).sum at he
        omega

theorem native_pgw_unique_row_at_parent {V U : Type*} (L : List (V×U))
    (h : (L.map Prod.fst).Nodup) {x y : V×U} (hx : x∈L) (hy : y∈L)
    (he : x.1=y.1) : x=y := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    have hN := List.nodup_cons.mp (show (a.1::L.map Prod.fst).Nodup from h)
    rcases List.mem_cons.mp hx with hx|hx <;> rcases List.mem_cons.mp hy with hy|hy
    · exact hx.trans hy.symm
    · subst x
      exact (hN.1 (List.mem_map.mpr ⟨y,hy,he.symm⟩)).elim
    · subst y
      exact (hN.1 (List.mem_map.mpr ⟨x,hx,he⟩)).elim
    · exact ih hN.2 hx hy

theorem native_pgw_index_row_children (L : List (ℕ×List ℕ))
    (h : (L.map Prod.fst).Nodup) (x : ℕ×List ℕ) (hx : x∈L) (b : ℕ) :
    (x.1,b)∈nativePgwIndexParentPairs L↔b∈x.2 := by
  unfold nativePgwIndexParentPairs
  constructor
  · intro hab
    obtain ⟨y,hy,hb⟩ := mem_biUnion.mp hab
    obtain ⟨c,hc,he⟩ := mem_image.mp hb
    have h1 : y.1=x.1 := congrArg (fun a : ℕ×ℕ=>a.1) he
    have h2 : c=b := congrArg (fun a : ℕ×ℕ=>a.2) he
    have h := native_pgw_unique_row_at_parent L h (List.mem_toFinset.mp hy) hx h1
    exact h2 ▸ h ▸ List.mem_toFinset.mp hc
  · intro h
    exact mem_biUnion.mpr ⟨x,List.mem_toFinset.mpr hx,mem_image.mpr ⟨b,List.mem_toFinset.mpr h,rfl⟩⟩

theorem native_pgw_index_rows_nodup (p k : ℕ) (ts : List (Option ℕ)) :
    ((nativePgwIndexRows p k ts).map Prod.fst).Nodup := by
  rw [native_pgw_index_rows_parent_labels]
  exact List.nodup_range'

def nativePgwMapRows {V : Type*} (f : ℕ→V) (L : List (ℕ×List ℕ)) : List (V×List V) :=
  L.map (fun x=>(f x.1,x.2.map f))

theorem native_pgw_map_rows_fifo {V : Type*} (f : ℕ→V) (L : List (ℕ×List ℕ)) (Q : List ℕ)
    (h : nativePgwFifoRows L Q) : nativePgwFifoRows (nativePgwMapRows f L) (Q.map f) := by
  induction L generalizing Q with
  | nil => change Q=[] at h; subst Q; rfl
  | cons x L ih =>
    obtain ⟨t,ht,hT⟩ := h
    subst Q
    refine ⟨t.map f,rfl,?_⟩
    rw [←List.map_append]
    exact ih _ hT

theorem native_pgw_map_rows_counts {V : Type*} (f : ℕ→V) (L : List (ℕ×List ℕ)) :
    nativePgwFifoCountList (nativePgwMapRows f L)=nativePgwFifoCountList L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change (List.map f x.2).length::nativePgwFifoCountList (nativePgwMapRows f L)=
      x.2.length::nativePgwFifoCountList L
    rw [List.length_map,ih]

theorem native_pgw_map_rows_births {V : Type*} (f : ℕ→V) (L : List (ℕ×List ℕ)) :
    nativePgwFifoBirthLabelList (nativePgwMapRows f L)=(nativePgwFifoBirthLabelList L).map f := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change x.2.map f++nativePgwFifoBirthLabelList (nativePgwMapRows f L)=
      (x.2++nativePgwFifoBirthLabelList L).map f
    rw [List.map_append,ih]

#print axioms native_pgw_index_row_children
#print axioms native_pgw_map_rows_fifo
end
end JSP960.CriticalQuery.FixedSample


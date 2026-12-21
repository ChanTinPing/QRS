module

public import CriticalQueryActualLateNativeCyclicPGWLabelledRows
public import CriticalQueryActualLateNativeReferenceForestAtomPGWFrame
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section

def nativePgwIndexRows : ℕ→ℕ→List (Option ℕ)→List (ℕ×List ℕ)
  | _,_,[]=>[]
  | p,k,none::xs=>nativePgwIndexRows p k xs
  | p,k,some a::xs=>(p,List.range' k a)::nativePgwIndexRows (p+1) (k+a) xs

def nativePgwRowPairs (x : ℕ×List ℕ) : Finset (ℕ×ℕ) :=
  x.2.toFinset.image (fun y=>(x.1,y))

def nativePgwIndexParentPairs (L : List (ℕ×List ℕ)) : Finset (ℕ×ℕ) :=
  L.toFinset.biUnion nativePgwRowPairs

theorem native_pgw_index_rows_cons_count (p k : ℕ) (ts : List (Option ℕ)) :
    nativePgwFifoCountList (nativePgwIndexRows p k ts)=nativePgwCountLetters ts := by
  induction ts generalizing p k with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih p k
    | some a =>
      change (List.range' k a).length::nativePgwFifoCountList
        (nativePgwIndexRows (p+1) (k+a) xs)=a::nativePgwCountLetters xs
      rw [List.length_range',ih]

theorem native_pgw_index_rows_birth_labels (p k : ℕ) (ts : List (Option ℕ)) :
    nativePgwFifoBirthLabelList (nativePgwIndexRows p k ts)=
      List.range' k (nativePgwCountLetters ts).sum := by
  induction ts generalizing p k with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih p k
    | some a =>
      change List.range' k a++nativePgwFifoBirthLabelList (nativePgwIndexRows (p+1) (k+a) xs)=
        List.range' k (a+(nativePgwCountLetters xs).sum)
      rw [ih]
      simpa only [Nat.one_mul] using (List.range'_append (s:=k) (m:=a)
        (n:=(nativePgwCountLetters xs).sum) (step:=1))

theorem native_pgw_index_rows_parent_labels (p k : ℕ) (ts : List (Option ℕ)) :
    (nativePgwIndexRows p k ts).map Prod.fst=
      List.range' p (nativePgwCountLetters ts).length := by
  induction ts generalizing p k with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih p k
    | some a =>
      change p::(nativePgwIndexRows (p+1) (k+a) xs).map Prod.fst=
        List.range' p ((nativePgwCountLetters xs).length+1)
      rw [ih]
      rfl

theorem native_pgw_index_rows_queue (p k : ℕ) (hpk : p≤k) (ts : List (Option ℕ))
    (h : nativePgwClosedWidthTape (k-p) ts) :
    nativePgwFifoRows (nativePgwIndexRows p k ts) (List.range' p (k-p)) := by
  induction ts generalizing p k with
  | nil =>
    have hZ : k-p=0 := h
    change List.range' p (k-p)=[]
    rw [hZ]
    rfl
  | cons x xs ih =>
    cases x with
    | none =>
      apply ih p k hpk
      suffices hZ : k-p=0 by rw [hZ]; exact h.2
      exact h.1
    | some a =>
      have hi : 0<k-p := h.1
      have hi' : k-p=(k-(p+1))+1 := by omega
      have hj : k-(p+1)+a=k+a-(p+1) := by omega
      have hp : p+1≤k+a := by omega
      have hTail : nativePgwClosedWidthTape (k+a-(p+1)) xs := by
        have hEq : k+a-(p+1)=k-p-1+a := by omega
        rw [hEq]
        exact h.2
      refine ⟨List.range' (p+1) (k-(p+1)),?_,?_⟩
      · rw [hi']; rfl
      · have hQueue : List.range' (p+1) (k-(p+1))++List.range' k a=
            List.range' (p+1) (k+a-(p+1)) := by
          have hK : p+1+(k-(p+1))=k := by omega
          calc
            _ = List.range' (p+1) (k-(p+1))++List.range' (p+1+(k-(p+1))) a := by rw [hK]
            _ = List.range' (p+1) (k-(p+1)+a) := by
              simpa only [Nat.one_mul] using (List.range'_append (s:=p+1) (m:=k-(p+1)) (n:=a) (step:=1))
            _ = _ := by rw [hj]
        exact hQueue ▸ ih (p+1) (k+a) hp hTail

theorem native_pgw_row_pairs_range (p k a : ℕ) :
    nativePgwRowPairs (p,List.range' k a)=(range a).image (fun i=>(p,k+i)) := by
  ext z
  simp only [nativePgwRowPairs,mem_image,List.mem_toFinset,List.mem_range'_1,mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j-k,by omega,by congr 1; omega⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨k+i,by omega,rfl⟩

theorem native_pgw_frame_fold_index_pairs (D : ForestPlantedOrdinalFrame) (ts : List (Option ℕ)) :
    (ts.foldl ForestPlantedOrdinalFrame.step D).parentPairs =
      D.parentPairs∪nativePgwIndexParentPairs (nativePgwIndexRows D.processed D.known ts) := by
  induction ts generalizing D with
  | nil => simp [nativePgwIndexParentPairs,nativePgwIndexRows]
  | cons a ts ih =>
    cases a with
    | none => exact ih D
    | some a =>
      rw [List.foldl_cons,ih]
      simp only [ForestPlantedOrdinalFrame.step,nativePgwIndexRows,nativePgwIndexParentPairs,
        List.toFinset_cons,biUnion_insert,union_assoc,native_pgw_row_pairs_range]

#print axioms native_pgw_index_rows_queue
#print axioms native_pgw_frame_fold_index_pairs
end
end JSP960.CriticalQuery.FixedSample


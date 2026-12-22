module

public import CriticalQueryVisibleCompatibleTV
public import CriticalQueryCanonicalPopHsq
@[expose] public section

/-! Common capped integer reports and Poisson oracle for marked FIFO.
Restart is an outer option, distinct from the unmarked bucket and from
overflow of a bucket. Decoding the queue needs only the size of each
reported birth batch, not the isomorphism type of its reached graph. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample FIFO Poissonization
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

abbrev FIFOColorReport (J : Type*) (W : ℕ) := Option J→Option (Fin (W+2))
abbrev VisibleFIFOReport (J : Type*) (W : ℕ) := Option (FIFOColorReport J W)

def visibleBirthCount {W : ℕ} (a : FIFOColorReport J W) : ℕ :=
  ∑ i, decodeWindow (a i)

def visibleFIFOState {W : ℕ} : List (VisibleFIFOReport J W)→ℕ×ℕ
  | [] => (0,0)
  | o::hs =>
    let h := visibleFIFOState hs
    match o with
    | none => (1,h.2+1)
    | some a => (h.1-1+visibleBirthCount a, h.2+visibleBirthCount a)

def visibleUpRates (r : ℕ) (q : ℝ) (slots : ℕ→J→ℕ) (width known : ℕ) : Option J→ℝ
  | some j => (r:ℝ)*q^2*(slots (width-1) j:ℝ)
  | none => max 0 (((r-known:ℕ):ℝ)*q -
      ∑ j, (r:ℝ)*q^2*(slots (width-1) j:ℝ))

omit [DecidableEq J] in
theorem visibleUpRates_nonneg (r : ℕ) (q : ℝ) (slots : ℕ→J→ℕ) (width known : ℕ) :
    ∀ i,0≤visibleUpRates r q slots width known i := by
  intro i
  cases i
  · exact le_max_left _ _
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)

omit [DecidableEq J] in
theorem visibleUpRates_exact_total (r : ℕ) (q : ℝ) (slots : ℕ→J→ℕ) (width known : ℕ)
    (h : (∑ j, (r:ℝ)*q^2*(slots (width-1) j:ℝ))≤((r-known:ℕ):ℝ)*q) :
    ∑ i, visibleUpRates r q slots width known i=((r-known:ℕ):ℝ)*q := by
  rw [Fintype.sum_option]
  unfold visibleUpRates
  rw [max_eq_right (sub_nonneg.mpr h)]
  ring

def visibleFIFOPoisson (r W : ℕ) (q : ℝ) (slots : ℕ→J→ℕ)
    (h : List (VisibleFIFOReport J W)) : FiniteLaw (VisibleFIFOReport J W) :=
  let d := visibleFIFOState h
  if d.1=0 then mapLaw (nilLaw : FiniteLaw PUnit.{1}) (fun _=>none)
  else
    let b := visibleUpRates r q slots d.1 d.2
    mapLaw (poiColors b (visibleUpRates_nonneg r q slots d.1 d.2) W) some

/-! Population-independent decoder on a physically clipped row. -/
omit [Fintype V] in
private theorem bucket_decode_min (W : ℕ) (xs : List V) (S : Finset V) (hn : xs.Nodup)
    (c : Fin xs.length→Option J) (b : Option J) :
    decodeWindow (markedEval c W (readBits xs S) b)=min (W+2)
      (∑ j : {j : Fin xs.length // c j=b}, if xs.get j.1∈S then 1 else 0) := by
  let z : Path (Option (Fin (W+2))) xs.length := mapPath (bitToWindow W) _ (readBits xs S)
  change decodeWindow (countFold W (bucketSize c b) ((reshape _ (colorBuckets c) z) b)) = _
  erw [decode_countFold]
  let f : {j : Fin xs.length // c j=b} ≃ Fin (bucketSize c b) := Fintype.equivFin _
  have ht (j : Fin (bucketSize c b)) :
      decodeWindow (pathEquiv _ (bucketSize c b) ((reshape _ (colorBuckets c) z) b) j) =
        if xs.get (f.symm j).1∈S then 1 else 0 := by
    let j' := (f.symm j).1
    simp only [reshape,Equiv.coe_fn_mk,bucketSize]
    erw [Equiv.apply_symm_apply]
    have hj : (colorBuckets c).symm ⟨b,j⟩ = j' := rfl
    erw [hj,pathEquiv_mapPath,pathEquiv_readBits _ _ hn]
    change decodeWindow (bitToWindow W (decide (xs.get j'∈S))) =
      (if xs.get j'∈S then 1 else 0)
    by_cases hs : xs.get j'∈S <;> simp only [hs,ite_true,ite_false,decide_true,decide_false,
      bitToWindow,Bool.false_eq_true,decodeWindow,Fin.val_one,Fin.val_zero]
  simp_rw [ht]
  congr 1
  apply Fintype.sum_equiv f.symm
  intros
  rfl
omit [Fintype V] in
theorem visibleBirthCount_of_marked (W : ℕ) (xs : List V) (S : Finset V)
    (hn : xs.Nodup) (hW : (xs.toFinset∩S).card≤W+2) (c : Fin xs.length→Option J) :
    visibleBirthCount (markedEval c W (readBits xs S))=(xs.toFinset∩S).card := by
  classical
  unfold visibleBirthCount
  simp only [bucket_decode_min W xs S hn]
  have hSum : (∑ b : Option J, ∑ j : {j : Fin xs.length // c j=b},
      if xs.get j.1∈S then (1:ℕ) else 0) =
      ∑ j : Fin xs.length,if xs.get j∈S then (1:ℕ) else 0 := by
    rw [←Fintype.sum_sigma']
    exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv c) _ _ (fun _=>rfl)
  have he : ((univ : Finset (Fin xs.length)).filter (fun j=>xs.get j∈S)).map
       ⟨xs.get,List.nodup_iff_injective_get.mp hn⟩=xs.toFinset∩S := by
    ext x
    simp only [mem_map,mem_filter,mem_univ,true_and,mem_inter,List.mem_toFinset,Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i,hi,he⟩=>⟨he ▸ xs.get_mem i,he ▸ hi⟩,fun ⟨hx,hS⟩=>by
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
      exact ⟨i,hi.symm ▸ hS,hi⟩⟩
  have hExact : (∑ b : Option J, ∑ j : {j : Fin xs.length // c j=b},
      if xs.get j.1∈S then (1:ℕ) else 0)=(xs.toFinset∩S).card := by
    rw [hSum,←Finset.card_filter,←he,card_map]
  rw [←hExact]
  apply sum_congr rfl
  intro j hj
  apply Nat.min_eq_right
  rw [←hExact] at hW
  exact (single_le_sum (fun b _=>Nat.zero_le (∑ j : {j : Fin xs.length // c j=b},
    if xs.get j.1∈S then (1:ℕ) else 0)) hj).trans hW

def trueVisibleFIFOReadout (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (bin : List V→V→J)
    (hist : List (Arrival (V:=V))) (z : Arrival (V:=V)) : VisibleFIFOReport J W :=
  let U := canonicalHistory G T hist
  match U.state.queue.current with
  | [] => none
  | x::old =>
    let L := old++U.state.queue.next
    let xs := (hostHits G x U.state.unseen).toList
    let col := fun j : Fin xs.length=>actualNeighborColor G x L.toFinset (bin L) (xs.get j)
    some (markedEval col W (readBits xs (retainedPayload z)))

omit [Fintype V] in
theorem true_visible_pop_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (bin : List V→V→J)
    (hist : List (Arrival (V:=V))) (x : V) (old : List V) (H : Finset V)
    (hPop : (canonicalHistory G T hist).state.queue.current=x::old)
    (hH : H⊆hostHits G x (canonicalHistory G T hist).state.unseen)
    (hCap : H.card≤W+2) :
    ∃ a, trueVisibleFIFOReadout G T W bin hist (some (.inl H))=some a ∧ visibleBirthCount a=H.card := by
  unfold trueVisibleFIFOReadout
  simp only [hPop,retainedPayload]
  refine ⟨_,rfl,?_⟩
  have hh : (((hostHits G x (canonicalHistory G T hist).state.unseen).toList).toFinset∩H)=H := by
    rw [toList_toFinset,inter_eq_right.mpr hH]
  rw [visibleBirthCount_of_marked _ _ _ (nodup_toList _) (by rwa [hh]),hh]

#print axioms true_visible_pop_count
#print axioms visibleUpRates_exact_total
end
end JSP960.CriticalQuery.Predictable

module

public import CriticalQueryActualOrdinalScriptCap
@[expose] public section

/-! Under the real good-count scheduler, vertices are popped in their
absolute discovery order, even across root insertions. At any cut all
previous parent ordinals therefore form an exact initial interval. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

def ordinalPopCount {W : ℕ} : List (IntegerAction W)→ℕ
  | []=>0
  | none::h=>ordinalPopCount h
  | some _::h=>ordinalPopCount h+1

def ordinalQueueSuffix (A : AbstractOrdinalFIFO) (p : ℕ) : Prop :=
  p≤A.known ∧ A.queue=List.range' p (A.known-p)

theorem actual_ordinal_queue_head {A : AbstractOrdinalFIFO} {p : ℕ}
    (h : ordinalQueueSuffix A p) (hn : A.queue≠[]) : A.queue.head?=some p := by
  have hp : 0<A.known-p := by
    by_contra hh
    have h0 : A.known-p=0 := by omega
    exact hn (by simp [h.2,h0])
  have hL : A.known-p=(A.known-p-1)+1 := by omega
  rw [h.2,hL,List.range'_succ,List.head?_cons]

theorem actual_ordinal_queue_suffix_step {W : ℕ} (A : AbstractOrdinalFIFO) (p cap : ℕ)
    (act : IntegerAction W) (h : ordinalQueueSuffix A p) (hGood : ordinalCountActionGood A cap act) :
    ordinalQueueSuffix (ordinalStep A act) (match act with | none=>p | some _=>p+1) := by
  obtain ⟨hp,hq⟩:=h
  cases act with
  | none =>
    have hm : A.known=p := by
      have hLen := congrArg List.length hq
      change A.queue=[] at hGood
      rw [hGood,List.length_nil,List.length_range'] at hLen
      omega
    refine ⟨by change p≤A.known+1; omega,?_⟩
    change [A.known]=List.range' p (A.known+1-p)
    rw [hm,show p+1-p=1 by omega]
    simp
  | some k =>
    have hP : p<A.known := by
      by_contra hZ
      have hL : A.known-p=0 := by omega
      exact hGood.1 (by rw [hq,hL]; rfl)
    refine ⟨by change p+1≤A.known+k.val; omega,?_⟩
    change A.queue.tail++List.range' A.known k.val=List.range' (p+1) (A.known+k.val-(p+1))
    have hL : A.known-p=(A.known-(p+1))+1 := by omega
    rw [hq,hL,List.range'_succ,List.tail_cons]
    symm
    rw [List.range'_eq_append_iff]
    refine ⟨A.known-(p+1),by omega,rfl,?_⟩
    congr 1 <;> omega

theorem actual_ordinal_queue_suffix_script {W : ℕ} (cap n : ℕ)
    (h : List (IntegerAction W)) (a : Path (IntegerAction W) n)
    (hGood : ordinalCountScriptGood cap n h a)
    (hQ : ordinalQueueSuffix (ordinalFromCounts h) (ordinalPopCount h)) :
    ordinalQueueSuffix (ordinalFromCounts (finalHistory n h a)) (ordinalPopCount (finalHistory n h a)) := by
  induction n generalizing h with
  | zero => exact hQ
  | succ n ih =>
    apply ih (a.1::h) a.2 hGood.2
    cases ha : a.1 with
    | none =>
      simpa only [ha,ordinalFromCounts,ordinalPopCount] using
        actual_ordinal_queue_suffix_step (ordinalFromCounts h) (ordinalPopCount h) cap
          none hQ (ha ▸ hGood.1)
    | some k =>
      simpa only [ha,ordinalFromCounts,ordinalPopCount] using
        actual_ordinal_queue_suffix_step (ordinalFromCounts h) (ordinalPopCount h) cap
          (some k) hQ (ha ▸ hGood.1)

theorem actual_ordinal_empty_start_suffix {W : ℕ} (cap n : ℕ)
    (a : Path (IntegerAction W) n) (hGood : ordinalCountScriptGood cap n [] a) :
    ordinalQueueSuffix (ordinalFromCounts (finalHistory n [] a)) (ordinalPopCount (finalHistory n [] a)) :=
  actual_ordinal_queue_suffix_script cap n [] a hGood (by simp [ordinalQueueSuffix,ordinalPopCount,ordinalFromCounts])

#print axioms actual_ordinal_empty_start_suffix
end
end JSP960.CriticalQuery.FixedSample

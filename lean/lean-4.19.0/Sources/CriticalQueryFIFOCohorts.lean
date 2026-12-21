module

public import Mathlib.Tactic
@[expose] public section

/-!
# Literal two-cohort FIFO geometry of active surplus bins
The old active queue never requires more than two generation intervals.
A generation prefix is made of complete child batches plus at most one
partial batch, regardless of the order chosen inside each batch.
-/
namespace JSP960.CriticalQuery.FIFO
variable {V : Type*}

structure Queue (V : Type*) where
  generation : ℕ
  current : List V
  next : List V

def active (Q : Queue V) : List V := Q.current ++ Q.next

def afterPop (Q : Queue V) (newborn : List V) : Queue V :=
  match Q.current with
  | [] => Q
  | _ :: rest =>
      if rest.isEmpty then ⟨Q.generation+1,Q.next++newborn,[]⟩
      else ⟨Q.generation,rest,Q.next++newborn⟩

def afterRestart (gen : ℕ) (root : V) : Queue V := ⟨gen,[root],[]⟩

theorem fifo_exact_pop (Q : Queue V) (newborn : List V) (h : Q.current ≠ []) :
    active (afterPop Q newborn) = (active Q).tail ++ newborn := by
  cases Q with
  | mk gen curr next =>
    cases curr with
    | nil => exact (h rfl).elim
    | cons x rest =>
      cases rest <;> simp [active,afterPop,List.append_assoc]

theorem fifo_exact_restart (gen : ℕ) (root : V) :
    active (afterRestart gen root) = [root] := rfl

def segment (q : List V) (off len : ℕ) : List V := (q.drop off).take len

/-- A wholly arbitrary observed contiguous bin of the old queue is the
concatenation of one interval from each of two cohorts. -/
theorem segment_split (curr next : List V) (off len : ℕ) :
    segment (curr++next) off len =
      segment curr off len ++ segment next (off-curr.length) (len-(curr.drop off).length) := by
  unfold segment
  rw [List.drop_append_eq_append_drop,List.take_append_eq_append_take]

theorem old_queue_split (Q : Queue V) (x : V) (rest : List V) (h : Q.current=x::rest)
    (off len : ℕ) :
    segment (active Q).tail off len =
      segment rest off len ++ segment Q.next (off-rest.length) (len-(rest.drop off).length) := by
  simpa only [active,h,List.cons_append,List.tail_cons] using
    segment_split rest Q.next off len

/-- Every within-cohort prefix spans a block of whole parent batches and
at most one partially consumed batch. The statement covers a prefix past
the end by falling into the already-complete alternative. -/
theorem take_flatten_batches (batches : List (List V)) (len : ℕ) :
    batches.flatten.take len = batches.flatten ∨
      ∃ (complete : List (List V)) (partialBatch : List V) (later : List (List V)) (t : ℕ),
        batches = complete ++ partialBatch :: later ∧
        t ≤ partialBatch.length ∧
        batches.flatten.take len = complete.flatten ++ partialBatch.take t := by
  induction batches generalizing len with
  | nil => simp
  | cons B bs ih =>
    by_cases h : len ≤ B.length
    · right
      exact ⟨[],B,bs,len,rfl,h,by
        simp only [List.flatten_cons,List.flatten_nil,List.nil_append,
          List.take_append_of_le_length h]⟩
    · have h' : B.length ≤ len := by omega
      have htake : (B ++ bs.flatten).take len =
          B ++ bs.flatten.take (len-B.length) := by
        rw [List.take_append_eq_append_take,List.take_of_length_le h']
      rcases ih (len-B.length) with hx | ⟨done,mid,more,t,hs,hmid,ht⟩
      · left
        simp only [List.flatten_cons,htake,hx]
      · right
        refine ⟨B::done,mid,more,t,by simp only [List.cons_append,hs],hmid,?_⟩
        simp only [List.flatten_cons,htake,ht,List.append_assoc]

#print axioms fifo_exact_pop
#print axioms old_queue_split
#print axioms take_flatten_batches
end JSP960.CriticalQuery.FIFO


module

public import CriticalQueryTrueOldTriples
public import CriticalQueryAdaptiveFactorial
@[expose] public section

/-!
# A vertex's retained neighborhood freezes after its own true batch
This is the reason only ordinary rare positive arrivals plus one special
child batch are needed to bound the terminal processed-parent overlap.
It does not assume those ordinary arrivals are mutually independent.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

def knownRetained (T : LiveState V) : Finset V := T.processed∪oldActive T

theorem knownRetained_pop (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : LiveState V) (x : V) (old born : List V) (h : T.queue.current=x::old) :
    knownRetained (actualPop G T x born)=knownRetained T∪born.toFinset := by
  have hPop := fifo_exact_pop T.queue born (by simp [h])
  have hQueue : active T.queue=x::(old++T.queue.next) := by simp [active,h]
  unfold knownRetained oldActive
  change insert x T.processed ∪ (active (afterPop T.queue born)).toFinset =
    T.processed ∪ (active T.queue).toFinset ∪ born.toFinset
  rw [hPop,hQueue,List.tail_cons,List.toFinset_append,List.toFinset_cons]
  ext y
  simp only [mem_union,mem_insert]
  tauto

theorem knownRetained_restart (T : LiveState V) (x : V) (hempty : active T.queue=[]) :
    knownRetained (actualRestart T x)=insert x (knownRetained T) := by
  unfold knownRetained oldActive
  change T.processed∪(active (afterRestart 0 x)).toFinset =
    insert x (T.processed∪(active T.queue).toFinset)
  rw [fifo_exact_restart,hempty]
  ext y
  simp [or_comm]

theorem TrueBFSStep.processed_mono (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {T F : LiveState V} {y : Observation V} (h : TrueBFSStep G S T y F) :
    T.processed⊆F.processed := by
  cases h with
  | pop => exact subset_insert _ _
  | restart => exact Subset.rfl

theorem TrueBFSStep.frozen_neighbor_support (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {T F : LiveState V} {y : Observation V}
    (h : TrueBFSStep G S T y F) (hT : liveInvariant G S T)
    (w : V) (hw : w∈T.processed) :
    hostHits G w (knownRetained F)=hostHits G w (knownRetained T) := by
  have hm := hT.2.2.2.2.2.2.1
  cases h with
  | pop x old ho born hn he =>
    rw [knownRetained_pop G T x old born ho]
    ext z
    simp only [hostHits,mem_filter,mem_union]
    constructor
    · rintro ⟨hz | hz,hW⟩
      · exact ⟨hz,hW⟩
      · rw [he] at hz
        obtain ⟨hzS,hc⟩ := mem_inter.mp hz
        exact (hm w hw z (mem_inter.mpr ⟨hzS,(mem_filter.mp hc).1⟩) hW).elim
    · exact fun ⟨hz,hW⟩ => ⟨Or.inl hz,hW⟩
  | restart x hE hx hd =>
    rw [knownRetained_restart T x hE]
    ext z
    simp only [hostHits,mem_filter,mem_insert]
    constructor
    · rintro ⟨rfl | hz,hW⟩
      · exact (hm w hw _ hx hW).elim
      · exact ⟨hz,hW⟩
    · exact fun ⟨hz,hW⟩ => ⟨Or.inr hz,hW⟩

theorem TrueBFSRun.frozen_neighbor_support (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {T F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S T ys F) (hT : liveInvariant G S T)
    (w : V) (hw : w∈T.processed) :
    hostHits G w (knownRetained F)=hostHits G w (knownRetained T) := by
  induction h with
  | nil => rfl
  | cons T U F y ys hy hys ih =>
    exact (ih (hy.invariant G S hT) (hy.processed_mono G S hw)).trans
      (hy.frozen_neighbor_support G S hT w hw)

/-- Ordinary nonnegative overlap remainder enters the large-bin Hellinger
bill quadratically. A pathwise maximum bound times the cumulative raw
triple tally is enough; no signed triple CLT is required. -/
theorem squared_overlap_budget {I : Type*} (F : Finset I) (q err : I→ℝ)
    (Q M : ℝ)
    (hq : ∀ i∈F,0≤q i ∧ q i≤Q) (he : ∀ i∈F,0≤err i ∧ err i≤M) :
    (∑ i∈F,(q i*err i)^2)≤Q^2*M*(∑ i∈F,err i) := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hq' := pow_le_pow_left₀ (hq i hi).1 (hq i hi).2 2
  have hh := mul_le_mul_of_nonneg_right hq' (sq_nonneg (err i))
  have hm := mul_le_mul_of_nonneg_right (he i hi).2 (he i hi).1
  nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg Q)]

#print axioms TrueBFSRun.frozen_neighbor_support
#print axioms squared_overlap_budget
end
end JSP960.CriticalQuery.FixedSample

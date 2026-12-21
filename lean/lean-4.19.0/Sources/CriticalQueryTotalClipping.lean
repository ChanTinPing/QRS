module

public import CriticalQueryExceptionalCenters
@[expose] public section

/-!
# Complete deterministic clipping bill on the genuine terminal FIFO
A local true clipping difference is bounded by the sum over its real
hidden centers. Sum first over time or first over those physical centers:
neither introduces additional multiplicity in the birth-time certificate.
-/
namespace JSP960.CriticalQuery.FixedSample.TrueChronology
open Finset FIFO Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {P S : Finset V} {K : ℕ}
variable (C : TrueChronology G P S K)

theorem population (i : ℕ) (hi : i≤K) :
    (C.state i).unseen=actualUnseen G P (C.state i).processed (C.state i).roots := by
  induction i with
  | zero => simp [C.initial,initialState,actualUnseen,neighborUnion]
  | succ i ih =>
    have hp : TrueBFSRun G S (C.state i) [C.obs i] (C.state (i+1)) :=
      .cons _ _ _ _ [] (C.transitions _ (by omega)) (.nil _)
    exact hp.actual_population G S P (ih (by omega))

def clippedOvercount (x0 : V) (i : ℕ) : ℕ :=
  let x := C.parent x0 i
  let L := C.liveTail i
  (∑ w∈hostHits G x P,hitsNat G L w)-
    ((hostHits G x (C.state i).unseen).filter (fun w=>1≤hitsNat G L w)).card

theorem local_clipping_charge (x0 : V) (i : ℕ) (hi : i∈C.popIndices) :
    C.clippedOvercount x0 i≤∑ w∈hostHits G (C.parent x0 i) P,C.centerCharge w i := by
  have hK := mem_range.mp (mem_filter.mp hi).1
  unfold clippedOvercount centerCharge
  rw [C.population i hK.le]
  exact active_raw_overcount_near_center_form G P _ _ _ _

theorem neighborPops_mem (w x0 : V) (i : ℕ) (hi : i∈C.popIndices) :
    i∈C.neighborPops w ↔ G.Adj (C.parent x0 i) w := by
  have hParent : C.parent w i=C.parent x0 i := by
    have hne := (mem_filter.mp hi).2
    unfold parent
    cases h : active (C.state i).queue with
    | nil => exact (hne h).elim
    | cons => rfl
  simp only [neighborPops,mem_filter,hi,true_and,hParent]
  exact G.adj_comm _ _

theorem total_clipping_charge (hS : S⊆P) (x0 : V) (M : ℕ)
    (hM : ∀ w∈P,hitsNat G S w≤M) :
    (∑ i∈C.popIndices,C.clippedOvercount x0 i)≤K*(M*(M+2*M^2))+
      ∑ w∈P.filter (fun w=>w∉(C.state K).processed),(C.centerCertificates w).card := by
  calc
    _ ≤ ∑ i∈C.popIndices,∑ w∈hostHits G (C.parent x0 i) P,C.centerCharge w i :=
      sum_le_sum fun i hi=>C.local_clipping_charge x0 i hi
    _ = ∑ w∈P,∑ i∈C.neighborPops w,C.centerCharge w i := by
      simp only [hostHits,sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro w hw
      rw [neighborPops,sum_filter]
      apply sum_congr rfl
      intro i hi
      have hEq := C.neighborPops_mem w x0 i hi
      simp only [neighborPops,mem_filter,hi,true_and] at hEq
      by_cases h : G.Adj (C.parent x0 i) w
      · simp [h,hEq.mpr h]
      · have hn : ¬G.Adj w (C.parent w i) := fun ht=>h (hEq.mp ht)
        simp [h,hn]
    _ ≤ _ := C.total_center_charge hS M hM

#print axioms local_clipping_charge
#print axioms total_clipping_charge
end
end JSP960.CriticalQuery.FixedSample.TrueChronology

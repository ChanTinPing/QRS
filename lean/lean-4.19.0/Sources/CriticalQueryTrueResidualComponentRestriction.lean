module

public import CriticalQueryTrueResidualComponentCount
public import CriticalQueryCanonicalScheduler
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem inter_under_subset_of_inter_eq {S S' U B : Finset V}
    (hEq : S∩U=S'∩U) (hB : B⊆U) : S∩B=S'∩B := by
  rw [show S∩B=(S∩U)∩B from by rw [inter_assoc,inter_eq_right.mpr hB],
    show S'∩B=(S'∩U)∩B from by rw [inter_assoc,inter_eq_right.mpr hB],hEq]

theorem fixedSampleComponentPops_congr_pool (G : SimpleGraph V) [DecidableRel G.Adj]
    (S S' : Finset V) (n : ℕ) (T : LiveState V) (hEq : S∩T.unseen=S'∩T.unseen) :
    fixedSampleComponentPops G S n T=fixedSampleComponentPops G S' n T := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    cases hQ:T.queue.current with
    | nil => simp [fixedSampleComponentPops,hQ]
    | cons x L =>
      have hS : children G x T.unseen S=children G x T.unseen S' :=
        inter_under_subset_of_inter_eq hEq (filter_subset _ _)
      simp only [fixedSampleComponentPops,fixedSampleComponentStep,hQ,hS]
      congr 1
      apply ih
      exact inter_under_subset_of_inter_eq hEq sdiff_subset

theorem fixedSampleComponentPops_remove_batch (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (n : ℕ) (T : LiveState V) (x : V) (L : List V) (hQ : T.queue.current=x::L) :
    fixedSampleComponentPops G S (n+1) T=
      1+fixedSampleComponentPops G (S\hostHits G x T.unseen) n
        (actualPop G T x (children G x T.unseen S).toList) := by
  simp only [fixedSampleComponentPops,fixedSampleComponentStep,hQ]
  congr 1
  apply fixedSampleComponentPops_congr_pool
  change S∩(T.unseen\hostHits G x T.unseen)=(S\hostHits G x T.unseen)∩(T.unseen\hostHits G x T.unseen)
  ext y
  simp only [mem_inter,mem_sdiff]
  tauto

theorem fixedSampleComponentPops_root_with_hidden_sample
    (G : SimpleGraph V) [DecidableRel G.Adj] (R S : Finset V) (v : V) (hv : v∈R)
    (hS : S⊆R.erase v) (n : ℕ) :
    fixedSampleComponentPops G S n (actualRestart (initialState R) v)=
      min n (rootedSampleComponent G (insert v S) v).card := by
  have hb : insert v S⊆R := insert_subset hv (hS.trans (erase_subset _ _))
  have he : S∩(actualRestart (initialState R) v).unseen=
      (insert v S)∩(actualRestart (initialState R) v).unseen := by
    change S∩R.erase v=(insert v S)∩R.erase v
    ext x
    simp only [mem_inter,mem_erase,mem_insert]
    tauto
  rw [fixedSampleComponentPops_congr_pool G S (insert v S) n _ he,
    fixedSampleComponentPops_root_size G R (insert v S) hb v (mem_insert_self ..)]

end
end JSP960.CriticalQuery.FixedSample

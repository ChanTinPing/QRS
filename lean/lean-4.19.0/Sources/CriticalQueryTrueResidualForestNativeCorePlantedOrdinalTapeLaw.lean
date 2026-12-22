module

public import CriticalQueryTrueResidualForestNativeCorePlantedClosedDecoder
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem forest_planted_eager_tape_history (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S : Finset V) (n : ℕ) (h : List (Arrival (V:=V)))
    (hh : ForestPlantedEagerHistory G T S h) :
    ForestPlantedEagerHistory G T S
      (finalHistory n h (forestPlantedEagerTape G (canonicalHistory G T h) S n)) := by
  induction n generalizing h with
  | zero => exact hh
  | succ n ih => exact ih _ (.step hh)

theorem forest_planted_final_history_counts {V : Type*} (W n : ℕ)
    (h : List (Arrival (V:=V))) (w : Path (Arrival (V:=V)) n) :
    finalHistory n (h.map (forestPlantedArrivalCount W))
      (mapPath (forestPlantedArrivalCount W) n w)=
      (finalHistory n h w).map (forestPlantedArrivalCount W) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => exact ih (w.1::h) w.2

omit [Fintype V] in
theorem forest_planted_ordinal_from_eager_tape (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (S : Finset V) (s W n : ℕ) :
    forestPlantedOrdinalFromTape s W n
      (mapPath (forestPlantedArrivalCount W) n (forestPlantedEagerTape G T S n))=
    forestPlantedHistoryFrame s W (finalHistory n [] (forestPlantedEagerTape G T S n)) := by
  change forestPlantedOrdinalDecode s ((finalHistory n []
    (mapPath (forestPlantedArrivalCount W) n (forestPlantedEagerTape G T S n))).reverse.map
      (Option.map Fin.val)) = forestPlantedHistoryFrame s W _
  unfold forestPlantedHistoryFrame
  have h := forest_planted_final_history_counts (V:=V) W n [] (forestPlantedEagerTape G T S n)
  simp only [List.map_nil] at h
  rw [h,←List.map_reverse,List.map_map]

set_option maxHeartbeats 1200000 in
theorem forest_planted_actual_joint_count_path (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W n : ℕ)
    (h : List (Option (Fin (W+3))×Arrival (V:=V))) :
    mapLaw (pathLaw
      (actualJointView (trueComponentKernel G T)
        (fun (_ : List (Arrival (V:=V)))=>forestPlantedArrivalCount W)) h n) (mapPath Prod.fst n)
    =mapLaw (pathLaw (trueComponentKernel G T) (h.map Prod.snd) n)
      (mapPath (forestPlantedArrivalCount W) n) := by
  classical
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    apply finite_law_eq_of_path_means
    intro g
    erw [pathMean_mapLaw,pathMean_mapLaw,pathLaw,pathLaw,pathMean_join_exact,pathMean_join_exact]
    let out := forestPlantedArrivalCount (V:=V) W
    let K := trueComponentKernel G T
    let J := actualJointView K (fun _=>out)
    let f := fun x : Option (Fin (W+3))×Arrival (V:=V)=>pathMean (pathLaw J (x::h) n)
        (fun w=>g (x.1,mapPath Prod.fst n w))
    have hStep (x : Option (Fin (W+3))×Arrival (V:=V)) :
        f x=pathMean (pathLaw K (x.2::h.map Prod.snd) n)
          (fun w=>g (x.1,mapPath out n w)) := by
      have he := congrArg (fun P=>pathMean P (fun w=>g (x.1,w))) (ih (x::h))
      simpa only [f,pathMean_mapLaw,List.map_cons] using! he
    change pathMean (mapLaw (K (h.map Prod.snd)) (fun z=>(out z,z))) f=_
    rw [pathMean_mapLaw]
    unfold pathMean
    apply sum_congr rfl
    intro x _
    simp only [Function.comp_apply]
    rw [hStep]
    rfl

theorem forest_planted_packet_actual_count_is_eager (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W n : ℕ) :
    mapLaw (pathLaw
      (actualJointView (trueComponentKernel G T)
        (fun (_ : List (Arrival (V:=V)))=>forestPlantedArrivalCount W)) [] n) (mapPath Prod.fst n)
    =mapLaw (retainedSliceLaw T.state.unseen T.quota T.valid)
      (fun X=>mapPath (forestPlantedArrivalCount W) n (forestPlantedEagerTape G T X n)) := by
  rw [forest_planted_actual_joint_count_path,List.map_nil,
    ←forest_planted_eager_full_law G T n,map_comp_law]
  rfl

#print axioms forest_planted_packet_actual_count_is_eager
#print axioms forest_planted_ordinal_from_eager_tape
end
end JSP960.CriticalQuery.FixedSample

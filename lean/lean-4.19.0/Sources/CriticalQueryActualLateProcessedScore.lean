module

public import CriticalQueryActualLatePopHostScore
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem chronological_births_mono_of_suffix {W : ℕ}
    (s h : List (IntegerAction W×OrderedArrival W V)) (hs : s<:+h) :
    ∃ t,chronologicalOrderedBirths h=chronologicalOrderedBirths s++t := by
  obtain ⟨a,rfl⟩:=hs
  induction a with
  | nil => exact ⟨[],(List.append_nil _).symm⟩
  | cons z a ih =>
    obtain ⟨t,ht⟩:=ih
    refine ⟨t++orderedArrivalBirthList z.2,?_⟩
    simp only [List.cons_append,chronologicalOrderedBirths,ht,List.append_assoc]

omit [Fintype V] in
theorem list_nodup_score_range (f : V→ℝ) (L : List V) (d : V)
    (hN : L.Nodup) :
    scoreSum f L.toFinset=∑ i∈range L.length,f (L.getD i d) := by
  have HH : ∀ k≤L.length,FIFO.weight f (L.take k)=∑ i∈range k,f (L.getD i d) := by
    intro k
    induction k with
    | zero => simp [FIFO.weight]
    | succ k ih =>
      intro hk
      have hK : k<L.length := by omega
      rw [List.take_succ_eq_append_getElem hK,weight_append,ih hK.le,sum_range_succ,
        List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hK,Option.getD_some]
      simp [FIFO.weight]
  rw [←weight_distinct_births_as_sum f L hN]
  simpa only [List.take_length] using HH L.length le_rfl

theorem actual_late_processed_prefix_score_le_host_score
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (K m : ℕ) (hm : m≤K) (hK : K≤Wh.K)
    (w : Path (IntegerAction W×OrderedArrival W V) K)
    (hw : 0<(pathLaw (orderedLiftKernel G (initCanonical univ Wh.r hr) W
      (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r))) [] K).mass w)
    (f : V→ℝ) (hf : ∀ v,0≤f v) :
    let T := initCanonical univ Wh.r hr
    let h := finalHistory m [] (takeTape K m hm w)
    scoreSum f (orderedFineCursor G T W h).state.processed≤liftedGoodHostScore f W K Wh.cap d w := by
  let T := initCanonical univ Wh.r hr
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let B := orderedLiftKernel G T W L
  let v := takeTape K m hm w
  let t := finalHistory K [] w
  let h := finalHistory m [] v
  let R := chronologicalOrderedBirths t
  let a := ((countLabelEquiv K).symm w).1
  have ht : h<:+t := actual_late_prefix_history_suffix K m hm [] w
  obtain ⟨z,hz⟩:=chronological_births_mono_of_suffix h t ht
  have hRoot := actual_literal_late_initial_invariant G Wh W d hr
  have hLen : ([] : List (IntegerAction W×OrderedArrival W V)).length+m≤Wh.K := by
    simpa using hm.trans hK
  have hLen' : ([] : List (IntegerAction W×OrderedArrival W V)).length+K≤Wh.K := by simpa using hK
  have hv := actual_late_takeTape_positive B K m hm [] w hw
  have hH := (actual_literal_late_physical_invariant_on_support G Wh T W d p hp hp1 m [] v
    hRoot hLen hv).2
  have hT := (actual_literal_late_physical_invariant_on_support G Wh T W d p hp hp1 K [] w
    hRoot hLen' hw).2
  have hP := hH.2.2.2.2
  change (orderedFineCursor G T W h).state.processed=
    ((chronologicalOrderedBirths h).take (ordinalPopCount (h.map Prod.fst))).toFinset at hP
  have hN := hT.2.2.2.1
  change R.Nodup at hN
  have hSub : ((chronologicalOrderedBirths h).take (ordinalPopCount (h.map Prod.fst))).toFinset⊆R.toFinset := by
    rw [show R=chronologicalOrderedBirths h++z from hz]
    intro y hy
    exact List.mem_toFinset.mpr (List.mem_append_left _
      ((List.take_sublist _ _).subset (List.mem_toFinset.mp hy)))
  have hG := actual_late_supported_count_good G T W Wh.r Wh.cap p hp hp1 K w hw
  have ha : t.map Prod.fst=finalHistory K [] a := actual_late_history_project Prod.fst K [] w
  have hSize := hT.1.aligned.1
  change (ordinalFromCounts (t.map Prod.fst)).known=R.length at hSize
  rw [ha] at hSize
  change scoreSum f (orderedFineCursor G T W h).state.processed≤liftedGoodHostScore f W K Wh.cap d w
  rw [hP,liftedGoodHostScore,ite_eq_left hG,liftedActualHostScore]
  apply (sum_le_sum_of_subset_of_nonneg hSub (fun y _ _=>hf y)).trans_eq
  change scoreSum f R.toFinset=∑ i : Fin ((ordinalFromCounts (finalHistory K [] a)).known),f (R.getD i.val d)
  rw [list_nodup_score_range f R d hN,Fin.sum_univ_eq_sum_range (fun i : ℕ=>f (R.getD i d)),hSize]

#print axioms actual_late_processed_prefix_score_le_host_score
end
end JSP960.CriticalQuery.FixedSample

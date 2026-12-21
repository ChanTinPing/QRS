module

public import CriticalQueryActualLateDiscardProbability
public import CriticalQueryActualLateCanonicalCutBias
public import CriticalQueryActualLateChronologicalDebtSum
public import CriticalQueryActualLateFixedHostSupport
public import CriticalQueryActualLateAggregateOneRow
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem true_row_all_old_reads_address_distinct
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hI : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length<Wh.K)
    (m : Fin (W+3)) (hC : ordinalCountActionGood (ordinalFromCounts (h.map Prod.fst)) Wh.cap (some m)) :
    ∃ x xs,(orderedFineCursor G T W h).state.queue.current=x::xs ∧
      m.val≤(hostHits G x (orderedFineCursor G T W h).state.unseen).card ∧
      ∀ e∈lateOrdinalSurplusMask Wh.r 0 0 (h.map Prod.fst) (some m),
        x≠(chronologicalOrderedBirths h).getD e.2.val d := by
  let S := orderedFineCursor G T W h
  let H := h.map Prod.fst
  let F := ordinalFromCounts H
  let L := chronologicalOrderedBirths h
  let p := ordinalPopCount H
  have hAlive : F.queue≠[] := hC.1
  have hMap : F.queue.map (fun i=>L.getD i d)=active S.state.queue := hI.1.aligned.2
  have hNon : S.state.queue.current≠[] := by
    intro hn
    have hN := hI.1.live.2.2.2.2.2.2.2 hn
    change S.state.queue.next=[] at hN
    have hN2 : active S.state.queue=[] := by simp [active,hn,hN]
    exact hAlive (List.map_eq_nil_iff.mp (hMap.trans hN2))
  obtain ⟨x,xs,hx⟩:=List.exists_cons_of_ne_nil hNon
  have hHd := actual_ordinal_queue_head hI.2.2.1 hAlive
  have hX := congrArg List.head? hMap
  rw [List.head?_map,hHd,active,hx,List.cons_append,List.head?_cons] at hX
  have hStarts : x=L.getD p d := (Option.some.inj hX).symm
  have hFit : ordinalCountFeasible G S (some m) 0 ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) :=
    pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0 h (some m)
      hI.1 hC hK Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun _=>Nat.cast_nonneg _) Wh.hostSize
  simp only [ordinalCountFeasible,hx] at hFit
  refine ⟨x,xs,hx,hFit.1,?_⟩
  intro e he hz
  have hpF : p<F.known := by
    have hQ := hI.2.2.1
    change ordinalQueueSuffix F p at hQ
    by_contra hNo
    have hu : F.known-p=0 := by omega
    exact hAlive (by rw [hQ.2,hu]; simp)
  let emb := labelsOrdinalEmbedding L hI.2.2.2.1 d F hI.1.aligned.1
  have la := literal_surplus_mask_positional Wh.r 0 0 (h.map Prod.fst) m e he
  have eq : emb ⟨p,hpF⟩=emb ⟨e.2.val,la.2.2.1⟩ := hStarts.symm.trans hz
  exact (Nat.ne_of_lt la.2.1) (congrArg Fin.val (emb.injective eq))

omit [Fintype V] [DecidableEq V] in
theorem frozen_count_calendar_shallow_sum {W : ℕ}
    (c : ℕ→IntegerAction W) (n depth : ℕ) :
    (∑ j∈range n,if (c j).isSome ∧
      (layerOrdinalFromCounts (finalHistory j [] (chronologicalFixedCounts c j))).queue.generation<depth then 1 else 0)=
      frozenShallowPopRows depth (finalHistory n [] (chronologicalFixedCounts c n)) := by
  have hs (j : ℕ) (h : List (IntegerAction W)) (a : Path (IntegerAction W) j) (t : IntegerAction W) :
      finalHistory (j+1) h (snocMarkPath j a t)=t::finalHistory j h a := by
    induction j generalizing h with
    | zero => rfl
    | succ j ih => exact ih (a.1::h) a.2
  induction n with
  | zero => simp [chronologicalFixedCounts,finalHistory,frozenShallowPopRows]
  | succ n ih =>
    rw [sum_range_succ,ih]
    change _=frozenShallowPopRows depth (finalHistory (n+1) []
      (snocMarkPath n (chronologicalFixedCounts c n) (c n)))
    rw [hs]
    cases hh : c n <;> simp [frozenShallowPopRows,hh]

omit [Fintype V] [DecidableEq V] in
theorem ordinal_good_count_bound_at_all_slots {W : ℕ} (cap : ℕ) (h : List (IntegerAction W))
    (hg : ordinalCountListGood cap h) (m : Fin (W+3)) (hm : some m∈h) : m.val≤cap := by
  induction h with
  | nil => simp at hm
  | cons a h ih =>
    rcases List.mem_cons.mp hm with he|he
    · subst a
      exact hg.2.2
    · exact ih hg.1 he

set_option maxHeartbeats 800000 in
theorem actual_frozen_full_to_retained_surplus_tv
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (W : ℕ)
    (d : V) (hr : Wh.r≤(univ : Finset V).card) (k B depth radius : ℕ)
    (hk : k≤Wh.K) (c : ℕ→IntegerAction W)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hSupport : 0<(pathLaw (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)) [] k).mass
      (chronologicalFixedCounts c k))
    (hWidth : ∀ j≤k,literalLayerWidthGood B (finalHistory j [] (chronologicalFixedCounts c j)))
    (hFresh : ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤FixedRawHostWindow.mean G/4) :
    let D := FixedRawHostWindow.mean G
    let T := initCanonical (univ : Finset V) Wh.r hr
    let counts := chronologicalFixedCounts c k
    let Q := orderedFixedReferenceCounts G T W k [] counts
    let full := actualLateMaskMarkSet G W Wh.r 0 0 d
    let retained := actualLateMaskMarkSet G W Wh.r depth radius d
    let F := fun g=>mapLaw Q (fun w=>mapPath Prod.snd k (fixedCountStampedTruth g k [] counts w))
    halfMassL1 (F full) (F retained)≤
      (4*(Wh.B:ℝ)/D)*
        (((k*Wh.cap*(Wh.cap+2)^radius:ℕ):ℝ)+
          ((Wh.cap*B*(ordinalCountRestarts (finalHistory k [] counts))*(Wh.cap+2)^depth:ℕ):ℝ)) := by
  classical
  letI : DecidableEq (OrderedArrival W V) := Classical.decEq _
  let D := FixedRawHostWindow.mean G
  let T := initCanonical (univ : Finset V) Wh.r hr
  let M := fun h=>orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h))
  let counts := chronologicalFixedCounts c k
  let Q := orderedFixedReferenceCounts G T W k [] counts
  let full := actualLateMaskMarkSet G W Wh.r 0 0 d
  let retained := actualLateMaskMarkSet G W Wh.r depth radius d
  let P := cappedIntegerReference (W:=W) p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let H := fun j=>finalHistory j [] (chronologicalFixedCounts c j)
  let bill := fun (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W)=>((lateDiscardedOrdinalPositions Wh.r depth radius (h.map Prod.fst) a).card:ℝ)*
    (4*(Wh.B:ℝ)/D)
  let legal := fun j=>ordinalCountListGood Wh.cap (H j)
  have hPos (j : ℕ) (hj : j≤k) : 0<(pathLaw P [] j).mass (chronologicalFixedCounts c j) :=
    chronological_count_prefix_positive P c k j hj hSupport
  have hGood (j : ℕ) (hj : j≤k) : legal j :=
    ordinal_count_list_good_of_script Wh.cap j [] (chronologicalFixedCounts c j) True.intro
      (literal_reference_good_full_script Wh.r Wh.cap p hp hp1 j [] (chronologicalFixedCounts c j) (hPos j hj))
  have hAct (j : ℕ) (hj : j<k) : ordinalCountActionGood (ordinalFromCounts (H j)) Wh.cap (c j) := by
    have hNext := hGood (j+1) hj
    have hs (j : ℕ) (past : List (IntegerAction W)) (w : Path (IntegerAction W) j) (a : IntegerAction W) :
        finalHistory (j+1) past (snocMarkPath j w a)=a::finalHistory j past w := by
      induction j generalizing past with
      | zero => rfl
      | succ j ih => exact ih (w.1::past) w.2
    change ordinalCountListGood Wh.cap (finalHistory (j+1) []
      (snocMarkPath j (chronologicalFixedCounts c j) (c j))) at hNext
    rw [hs] at hNext
    exact hNext.2
  let debt := fun h a=>probability (M h a) (fun z=>full h a z≠retained h a z)
  let N := fun j=>(if (c j).isSome ∧ (layerOrdinalFromCounts (H j)).queue.generation<depth
    then Wh.cap*B else 0)+Wh.cap*(Wh.cap+2)^radius
  have hPoint (j : ℕ) (hj : j<k) :
      pathMean (fixedCountExplicitUpdates M j [] (chronologicalFixedCounts c j))
        (fun w=>debt (finalHistory j [] (zipCountLabels j (chronologicalFixedCounts c j) w)) (c j))≤
        (N j:ℝ)*(4*(Wh.B:ℝ)/D) := by
    let Qj := orderedFixedReferenceCounts G T W j [] (chronologicalFixedCounts c j)
    apply (finite_path_mean_le_positive Qj _ (fun _=>(N j:ℝ)*(4*(Wh.B:ℝ)/D)) ?_).trans
      ((finite_path_mean_const Qj _).le)
    intro z hz
    let h := finalHistory j [] (zipCountLabels j (chronologicalFixedCounts c j) z)
    have hC : h.map Prod.fst=H j := finalHistory_zipped_counts j [] (chronologicalFixedCounts c j) z
    have hLen : h.length<Wh.K := by
      have hN : h.length=j := by simp [h,length_finalHistory_ordinal]
      rw [hN]
      exact hj.trans_le hk
    cases hm : c j with
    | none =>
      change debt h none≤_
      simp [debt,full,retained,actualLateMaskMarkSet,probability]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) Wh.mean_pos.le)
    | some m =>
      have hi := (fixed_count_support_has_all_literal_invariants G Wh W d hr p hp hp1 j (hj.trans_le hk).le
        (chronologicalFixedCounts c j) z (hPos j hj.le) hz).1
      have he : ordinalCountActionGood (ordinalFromCounts (h.map Prod.fst)) Wh.cap (some m) := by
        rw [hC,←hm]
        exact hAct j hj
      obtain ⟨x,xs,hNow,hmFit,hDiff⟩:=true_row_all_old_reads_address_distinct G Wh T W d h hi hLen m he
      have hRoom := literal_late_room_from_physical_host G Wh T W d h hi hLen.le hFresh x xs hNow
      change debt h (some m)≤_
      apply (literal_one_row_discard_probability G Wh T W depth radius d D Wh.mean_pos
        h x xs hNow hRoom m hmFit hDiff).trans
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (by positivity) Wh.mean_pos.le)
      have hN := literal_discarded_mask_card_bound Wh.r depth radius Wh.cap B
        (H j) (c j) (hGood j hj.le) (ordinal_cap_of_counts_list Wh.cap _ (ordinal_good_count_bound_at_all_slots Wh.cap _ (hGood j hj.le)))
        (literal_layer_width_flat_bound Wh.cap B _ (hGood j hj.le) (hWidth j hj.le)) (hAct j hj)
      rw [hC,←hm]
      exact_mod_cast hN
  have hDebt := fixed_count_calendar_debt_by_prefixes M debt [] c k
    (fun j=>(N j:ℝ)*(4*(Wh.B:ℝ)/D)) hPoint
  have hTV := (halfMassL1_maps_same_sample Q (fun w=>mapPath Prod.snd k
      (fixedCountStampedTruth full k [] counts w)) (fun w=>mapPath Prod.snd k
      (fixedCountStampedTruth retained k [] counts w))).trans
    ((probability_mono Q _ _ (fun w hn he=>hn (congrArg (mapPath Prod.snd k) he))).trans
      (fixed_count_deterministic_stamps_disagreement M full retained debt (fun _ _=>le_rfl) k [] counts))
  apply (hTV.trans hDebt).trans
  have hSum : (∑ j∈range k,N j)≤k*Wh.cap*(Wh.cap+2)^radius+
      Wh.cap*B*ordinalCountRestarts (H k)*(Wh.cap+2)^depth := by
    unfold N
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
    have he : (∑ j∈range k,if (c j).isSome ∧
      (layerOrdinalFromCounts (H j)).queue.generation<depth then Wh.cap*B else 0)=
      (Wh.cap*B)*frozenShallowPopRows depth (H k) := by
      rw [←frozen_count_calendar_shallow_sum c k depth,mul_sum]
      apply sum_congr rfl
      intro j _
      split <;> simp
    rw [he]
    have hg:=frozen_shallow_pop_rows_bound Wh.cap depth (H k) (hGood k le_rfl)
      (ordinal_cap_of_counts_list Wh.cap _ (ordinal_good_count_bound_at_all_slots Wh.cap _ (hGood k le_rfl)))
    have bound := Nat.mul_le_mul_left (Wh.cap*B) hg
    rw [Nat.mul_assoc (Wh.cap*B) (ordinalCountRestarts (H k)) ((Wh.cap+2)^depth)] at *
    nlinarith only [bound]
  rw [←sum_mul,←Nat.cast_sum]
  have hh : ((∑ j∈range k,N j:ℕ):ℝ)≤
      ((k*Wh.cap*(Wh.cap+2)^radius:ℕ):ℝ)+((Wh.cap*B*ordinalCountRestarts (H k)*(Wh.cap+2)^depth:ℕ):ℝ) := by
    exact_mod_cast hSum
  exact (mul_le_mul_of_nonneg_right hh (div_nonneg (by positivity) Wh.mean_pos.le : 0≤4*(Wh.B:ℝ)/D)).trans_eq (by ring)

#print axioms actual_frozen_full_to_retained_surplus_tv
end
end JSP960.CriticalQuery.FixedSample


module

public import CriticalQueryActualLateMaskPhysicalLaw
public import CriticalQueryActualLateLayerAlignment
public import CriticalQueryActualOldHostLossWitness
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem literal_late_room_from_physical_host
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hInv : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length≤Wh.K)
    (hFresh : ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤FixedRawHostWindow.mean G/4)
    (x : V) (xs : List V) (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs) :
    FixedRawHostWindow.mean G/4≤((hostHits G x (orderedFineCursor G T W h).state.unseen).card:ℝ) := by
  let S := orderedFineCursor G T W h
  let B := hostHits G x S.state.unseen
  have hxA : x∈oldActive S.state := by
    change S.state.queue.current=x::xs at hNow
    simp [oldActive,active,hNow]
  have hxP : x∉S.state.processed := fun he=>disjoint_left.mp hInv.1.live.2.2.2.1 hxA he
  have hD := deterministic_full_host_fresh_debt G S.state.processed S.state.roots x hxP Wh.B Wh.codegrees
  rw [←hInv.1.unseen] at hD
  change (neighbors G x).card≤B.card+S.state.processed.card*Wh.B+S.state.roots.card at hD
  have hP := hInv.1.proc.trans hK
  have hR := hInv.1.roots.trans hK
  change S.state.processed.card≤Wh.K at hP
  change S.state.roots.card≤Wh.K at hR
  have hNum : (neighbors G x).card≤B.card+(Wh.K*Wh.B+Wh.K) := by
    have hh := Nat.mul_le_mul_right Wh.B hP
    omega
  have hh : degreeReal G x≤(B.card:ℝ)+((Wh.K*Wh.B+Wh.K:ℕ):ℝ) := by
    change ((neighbors G x).card:ℝ)≤_
    exact_mod_cast hNum
  change FixedRawHostWindow.mean G/4≤(B.card:ℝ)
  have hDeg : FixedRawHostWindow.mean G/2≤degreeReal G x := Wh.mean_min x
  linarith only [hDeg,hFresh,hh]

theorem literal_late_admissible_row_addresses
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hInv : literalLatePhysicalInvariant G Wh T W d h)
    (hAlign : literalLayerAlignment G T W d h)
    (hK : h.length<Wh.K) (m : Fin (W+3))
    (hC : ordinalCountActionGood (ordinalFromCounts (h.map Prod.fst)) Wh.cap (some m))
    (depth radius : ℕ) (hDeep : 2≤depth)
    (hOpen : (lateLocalRetainedMask Wh.r depth radius (h.map Prod.fst) m).Nonempty) :
    ∃ x xs,
      (orderedFineCursor G T W h).state.queue.current=x::xs ∧
      2≤(orderedFineCursor G T W h).state.queue.generation ∧
      x=(chronologicalOrderedBirths h).getD (ordinalPopCount (h.map Prod.fst)) d ∧
      m.val≤(hostHits G x (orderedFineCursor G T W h).state.unseen).card ∧
      ∀ z : ↥(lateLocalRetainedMask Wh.r depth radius (h.map Prod.fst) m),
        x≠(chronologicalOrderedBirths h).getD z.val.2.val d := by
  classical
  let S := orderedFineCursor G T W h
  let H := h.map Prod.fst
  let F := ordinalFromCounts H
  let lab := chronologicalOrderedBirths h
  let q := ordinalPopCount H
  let E := lateLocalRetainedMask Wh.r depth radius H m
  have hAlive : F.queue≠[] := hC.1
  have hMap : F.queue.map (fun i=>lab.getD i d)=active S.state.queue := hInv.1.aligned.2
  have hNon : S.state.queue.current≠[] := by
    intro hn
    have hN := hInv.1.live.2.2.2.2.2.2.2 hn
    change S.state.queue.next=[] at hN
    have hN2 : active S.state.queue=[] := by simp [active,hn,hN]
    apply hAlive
    exact List.map_eq_nil_iff.mp (hMap.trans hN2)
  obtain ⟨x,xs,hx⟩:=List.exists_cons_of_ne_nil hNon
  have hHd := actual_ordinal_queue_head hInv.2.2.1 hAlive
  have hX := congrArg List.head? hMap
  rw [List.head?_map,hHd,active,hx,List.cons_append,List.head?_cons] at hX
  have hStarts : x=lab.getD q d := (Option.some.inj hX).symm
  have hRdy : ordinalCountFeasible G S (some m) 0 ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) :=
    pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0 h (some m)
      hInv.1 hC hK Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun _=>Nat.cast_nonneg _) Wh.hostSize
  simp only [ordinalCountFeasible,hx] at hRdy
  have hG : 2≤S.state.queue.generation := by
    have hGen := congrArg Queue.generation hAlign
    change (layerOrdinalFromCounts H).queue.generation=S.state.queue.generation at hGen
    rw [←hGen]
    apply hDeep.trans
    apply Classical.byContradiction
    intro hn
    have hZ : E=∅ := by simp [E,lateLocalRetainedMask,hn]
    apply (nonempty_iff_ne_empty.mp hOpen) hZ
  refine ⟨x,xs,hx,hG,hStarts,hRdy.1,?_⟩
  intro z hz
  have hn := hInv.2.2.2.1
  let e := labelsOrdinalEmbedding lab hn d F hInv.1.aligned.1
  have hQ : q<F.known := by
    have H' : q∈F.queue := by
      change F.queue.head?=some q at hHd
      cases hh : F.queue with
      | nil => simp [hh] at hHd
      | cons y ys => simp [hh] at hHd; simp [hHd]
    exact (ordinal_from_counts_invariant H).1 _ H'
  have hMask : (lateLocalPositionEmbedding m) z.val∈lateOrdinalSurplusMask Wh.r depth radius H (some m) := by
    rw [←late_local_mask_maps_to_ordinal_mask]
    exact mem_map.mpr ⟨z.val,z.property,rfl⟩
  have hP := literal_surplus_mask_positional Wh.r depth radius H m _ hMask
  have hf : z.val.2.val<F.known := hP.2.2.1
  have hqz : q<z.val.2.val := hP.2.1
  have he : e ⟨q,hQ⟩=e ⟨z.val.2.val,hf⟩ := hStarts.symm.trans hz
  exact (Nat.ne_of_lt hqz) (congrArg Fin.val (e.injective he))

#print axioms literal_late_admissible_row_addresses
end
end JSP960.CriticalQuery.FixedSample


module

public import CriticalQueryPhysicalPairLiteralRate
public import CriticalQueryOrderedTruePop
@[expose] public section

/-! Positive atoms of the actual fixed-count update give the row
certificate and propagate ordinal alignment automatically. The input
is just numerical/action feasibility, not an assumed label geometry. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def physicalCountOrdinalAligned (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) : Prop :=
  let A := ordinalFromCounts (h.map Prod.fst)
  let L := chronologicalOrderedBirths h
  A.known=L.length ∧ A.queue.map (fun i=>L.getD i d)=active (orderedFineCursor G T W h).state.queue

def ordinalCountFeasible (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) {W : ℕ} (a : IntegerAction W) (D loss : ℝ) : Prop :=
  match T.state.queue.current,a with
  | [],none => 0<T.quota
  | x::_,some m =>
    let U := T.state.unseen
    let B := hostHits G x U
    m.val≤B.card ∧ m.val≤T.quota ∧ T.quota-m.val≤(U\B).card ∧
      D≤((neighbors G x).card:ℝ) ∧ ((neighbors G x).card:ℝ)-(B.card:ℝ)≤loss
  | _,_ => False

theorem positive_fixed_pop_draw_supported
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (x : V) (U : Finset V) (k : ℕ) (hk : k≤U.card) (m : Fin (W+3))
    (hFit : m.val≤(hostHits G x U).card) (z : OrderedArrival W V)
    (hz : 0<(orderedCursorUpdate G W (.pop x U k hk) (some m)).mass z) :
    ∃ w : Path (Option V) m.val,z=orderedChildPayload m w ∧
      orderedDrawAdmissible (hostHits G x U) m.val w := by
  simp only [orderedCursorUpdate,dif_pos hFit,physicalOrderedChildFiber] at hz
  obtain ⟨w,he,hp⟩:=positive_mapLaw_has_source _ _ _ hz
  refine ⟨w,he.symm,?_⟩
  by_contra hw
  rw [ordered_draw_atom,if_neg hw] at hp
  exact (lt_irrefl _) hp

omit [Fintype V] in
theorem actual_ordered_restart_preserves_ordinal_labels
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (T : CanonicalCursor V)
    (x : V) (hX : x∈T.state.unseen) (hT : T.state.queue.current=[]) (hQ : 0<T.quota)
    (h : List (IntegerAction W×OrderedArrival W V)) (d : V)
    (hAligned : (ordinalFromCounts (h.map Prod.fst)).known=(chronologicalOrderedBirths h).length) :
    let h' := (none,some (.inr x))::h
    let A' := ordinalFromCounts (h'.map Prod.fst)
    let L' := chronologicalOrderedBirths h'
    let T' := orderedCanonicalAdvance G W T (some (.inr x))
    A'.known=L'.length ∧ A'.queue.map (fun i=>L'.getD i d)=active T'.state.queue := by
  dsimp only
  have hFit : T.quota-1≤(T.state.unseen.erase x).card := by
    have hh := card_erase_add_one hX
    have ht := T.valid
    omega
  have hB : x∈T.state.unseen ∧ 0<T.quota ∧ T.quota-1≤(T.state.unseen.erase x).card := ⟨hX,hQ,hFit⟩
  simp only [orderedCanonicalAdvance,hT,eraseOrderArrival,canonicalAdvance,dif_pos hB,ordinalFromCounts,
    chronologicalOrderedBirths,orderedArrivalBirthList,ordinalStep,List.map_cons,Prod.fst,List.map_singleton,
    hAligned,List.length_append,List.length_singleton]
  constructor
  · trivial
  · rw [List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
    simp [actualRestart,afterRestart,active]

theorem positive_fixed_count_row_certificate
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (d : V) (D loss : ℝ)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W)
    (z : OrderedArrival W V)
    (hAl : physicalCountOrdinalAligned G T W d h)
    (hF : ordinalCountFeasible G (orderedFineCursor G T W h) a D loss)
    (hz : 0<(orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a).mass z) :
    PairOrdinalPhysicalRow G T W d D loss h a z ∧
      physicalCountOrdinalAligned G T W d ((a,z)::h) := by
  let C := orderedFineCursor G T W h
  change ordinalCountFeasible G C a D loss at hF
  change 0<(orderedCursorUpdate G W (canonicalArrival C) a).mass z at hz
  have hNext (z : OrderedArrival W V) (a : IntegerAction W) :
      orderedFineCursor G T W ((a,z)::h)=orderedCanonicalAdvance G W C z := rfl
  cases hQ : C.state.queue.current <;> cases a
  · have hp : 0<C.quota := by simpa only [ordinalCountFeasible,hQ] using hF
    have hU : C.state.unseen.Nonempty := card_pos.mp (hp.trans_le C.valid)
    have hA : C.state.unseen.Nonempty ∧ 0<C.quota := ⟨hU,hp⟩
    simp only [canonicalArrival,hQ,dif_pos hA,orderedCursorUpdate] at hz
    obtain ⟨x,he,hX⟩:=positive_mapLaw_has_source _ _ _ hz
    have hX' : x∈C.state.unseen := by
      by_contra hm
      change 0<(if x∈C.state.unseen then 1/(C.state.unseen.card:ℝ) else 0) at hX
      rw [if_neg hm] at hX
      exact (lt_irrefl _) hX
    subst z
    refine ⟨PairOrdinalPhysicalRow.root x hAl.1,?_⟩
    have hh := actual_ordered_restart_preserves_ordinal_labels G W C x hX' hQ hp h d hAl.1
    unfold physicalCountOrdinalAligned
    rw [hNext]
    exact hh
  · simp only [ordinalCountFeasible,hQ] at hF
  · simp only [ordinalCountFeasible,hQ] at hF
  · rename_i x xs m
    simp only [ordinalCountFeasible,hQ] at hF
    obtain ⟨hFit,hQuota,hPool,hRoom,hLoss⟩:=hF
    have hAct : canonicalArrival C=.pop x C.state.unseen C.quota C.valid := by unfold canonicalArrival; rw [hQ]
    rw [hAct] at hz
    obtain ⟨w,rfl,hw⟩:=positive_fixed_pop_draw_supported G W x C.state.unseen C.quota C.valid
      m hFit z hz
    refine ⟨PairOrdinalPhysicalRow.pop x xs m w hQ hw hFit hRoom hLoss hAl,?_⟩
    obtain ⟨hN,hLen,hSub⟩:=ordered_draw_admissible_geometry _ _ _ hw
    have hm' : (drawnOrderFinset m.val w).card=m.val := by
      rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hN,hLen]
    have hf : let H := drawnOrderFinset m.val w
         H⊆hostHits G x C.state.unseen ∧ H.card≤C.quota ∧
          C.quota-H.card≤(C.state.unseen\hostHits G x C.state.unseen).card := by
      dsimp only
      rw [hm']
      exact ⟨hSub,hQuota,hPool⟩
    have hh := actual_ordered_pop_preserves_ordinal_labels G W C x xs m w hQ hf hw h d hAl
    unfold physicalCountOrdinalAligned
    rw [hNext]
    exact hh

#print axioms positive_fixed_count_row_certificate
end
end JSP960.CriticalQuery.FixedSample

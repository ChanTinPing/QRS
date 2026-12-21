module

public import CriticalQueryActualLateCountMarginal
public import CriticalQueryActualLatePhysicalInvariant
public import CriticalQueryActualLateTallyTelescope
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_late_root_inventory_advance
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W r cap : ℕ) (d : V) (D L : ℝ)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) (z : OrderedArrival W V)
    (hi : PairReplayLedger G T W d r cap h)
    (hF : ordinalCountFeasible G (orderedFineCursor G T W h) a D L)
    (hz : 0<(orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a).mass z) :
    (orderedFineCursor G T W ((a,z)::h)).state.roots.card =
      (orderedFineCursor G T W h).state.roots.card+(if a=none then 1 else 0) := by
  let C := orderedFineCursor G T W h
  let C' := orderedCanonicalAdvance G W C z
  change ordinalCountFeasible G C a D L at hF
  change 0<(orderedCursorUpdate G W (canonicalArrival C) a).mass z at hz
  change C'.state.roots.card=C.state.roots.card+_
  cases hNow : C.state.queue.current <;> cases a
  · have hp' : 0<C.quota := by simpa only [ordinalCountFeasible,hNow] using hF
    have hFit : C.state.unseen.Nonempty ∧ 0<C.quota :=
      ⟨card_pos.mp (hp'.trans_le C.valid),hp'⟩
    have hArr : canonicalArrival C=.root C.state.unseen hFit.1 := by simp [canonicalArrival,hNow,hFit]
    rw [hArr] at hz
    obtain ⟨x,he,hX⟩:=positive_mapLaw_has_source _ _ _ hz
    have hx : x∈C.state.unseen := by
      by_contra hn
      change 0<(if x∈C.state.unseen then 1/(C.state.unseen.card:ℝ) else 0) at hX
      simp [hn] at hX
    subst z
    have hQ : C.quota-1≤(C.state.unseen.erase x).card := by
      have hh:=card_erase_add_one hx
      have hv:=C.valid
      omega
    have hGood : x∈C.state.unseen ∧ 0<C.quota ∧ C.quota-1≤(C.state.unseen.erase x).card :=
      ⟨hx,hp',hQ⟩
    have hC' : C'=⟨actualRestart C.state x,C.quota-1,hQ⟩ := by
      simp only [C',orderedCanonicalAdvance,hNow,eraseOrderArrival,canonicalAdvance,dif_pos hGood]
    have hxR : x∉C.state.roots := by
      intro hxR
      have huu : x∈actualUnseen G univ C.state.processed C.state.roots := hi.unseen ▸ hx
      exact (mem_sdiff.mp huu).2 (mem_union_left _ hxR)
    simp [hC',actualRestart,card_insert_of_not_mem hxR]
  · simp only [ordinalCountFeasible,hNow] at hF
  · simp only [ordinalCountFeasible,hNow] at hF
  · rename_i x xs k
    simp only [ordinalCountFeasible,hNow] at hF
    obtain ⟨hFit,hq,hLeft,_,_⟩:=hF
    have hArr : canonicalArrival C=.pop x C.state.unseen C.quota C.valid := by unfold canonicalArrival; rw [hNow]
    rw [hArr] at hz
    obtain ⟨w,rfl,hw⟩:=positive_fixed_pop_draw_supported G W x C.state.unseen C.quota C.valid k hFit z hz
    obtain ⟨hN',hLen,hSub⟩:=ordered_draw_admissible_geometry _ _ _ hw
    have hm : (drawnOrderFinset k.val w).card=k.val := by
      rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hN',hLen]
    have hFit' : let B := drawnOrderFinset k.val w
        B⊆hostHits G x C.state.unseen ∧ B.card≤C.quota ∧
          C.quota-B.card≤(C.state.unseen\hostHits G x C.state.unseen).card :=
      ⟨hSub,by rwa [hm],by rwa [hm]⟩
    have hP := ordered_canonical_update_pop G W C x xs k w hNow hFit'
    change (orderedCanonicalAdvance G W C (orderedChildPayload k w)).state.roots.card=_
    simp [hP,actualPop]

theorem actual_late_root_inventory_along
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hi : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length+n≤Wh.K)
    (hEq : (orderedFineCursor G T W h).state.roots.card=ordinalCountRestarts (h.map Prod.fst))
    (hw : 0<(pathLaw (orderedLiftKernel G T W
      (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r))) h n).mass w) :
    let H := finalHistory n h w
    (orderedFineCursor G T W H).state.roots.card=ordinalCountRestarts (H.map Prod.fst) := by
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let K := orderedLiftKernel G T W L
  induction n generalizing h with
  | zero => exact hEq
  | succ n ih =>
    have hLen : h.length<Wh.K := by omega
    change 0<(K h).mass w.1*(pathLaw K (w.1::h) n).mass w.2 at hw
    have hw1 := pos_of_mul_pos_left hw ((pathLaw K (w.1::h) n).nonneg _)
    have hw2 := pos_of_mul_pos_right hw ((K h).nonneg _)
    let M := orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h))
    change 0<(L (h.map Prod.fst)).mass w.1.1*(M w.1.1).mass w.1.2 at hw1
    have ha := pos_of_mul_pos_left hw1 ((M w.1.1).nonneg _)
    have hz := pos_of_mul_pos_right hw1 ((L (h.map Prod.fst)).nonneg _)
    have hA := literal_reference_support_good Wh.r Wh.cap p hp hp1 (h.map Prod.fst) w.1.1 ha
    have hF := pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0 h w.1.1
      hi.1 hA hLen Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun _=>Nat.cast_nonneg _) Wh.hostSize
    have hi' := actual_literal_late_physical_invariant_step G Wh T W d p hp hp1 h w.1.1 w.1.2 hi hLen ha hz
    have hTail : (w.1::h).length+n≤Wh.K := by simp only [List.length_cons]; omega
    have hS := actual_late_root_inventory_advance G T W Wh.r Wh.cap d 0 _ h w.1.1 w.1.2 hi.1 hF hz
    refine ih (w.1::h) w.2 hi' hTail ?_ hw2
    rw [show (w.1.1,w.1.2)=w.1 by rfl] at hS
    rw [hS,hEq,List.map_cons]
    cases ha' : w.1.1 <;> simp [ha',ordinalCountRestarts]

theorem actual_late_inventory_on_prefix
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (K m : ℕ) (hm : m≤K) (hK : K≤Wh.K)
    (w : Path (IntegerAction W×OrderedArrival W V) K)
    (hw : 0<(pathLaw (orderedLiftKernel G (initCanonical univ Wh.r hr) W
      (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r))) [] K).mass w) :
    let T := initCanonical univ Wh.r hr
    let h := finalHistory m [] (takeTape K m hm w)
    let a := finalHistory m [] (takeTape K m hm (mapPath Prod.fst K w))
    let S := orderedFineCursor G T W h
    (active S.state.queue).length=(ordinalFromCounts a).queue.length ∧
      S.state.roots.card=ordinalCountRestarts a := by
  let T := initCanonical univ Wh.r hr
  let L := cappedIntegerReference (W:=W) p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let P := orderedLiftKernel G T W L
  let v := takeTape K m hm w
  let h := finalHistory m [] v
  let a := finalHistory m [] (takeTape K m hm (mapPath Prod.fst K w))
  let S := orderedFineCursor G T W h
  have ha : h.map Prod.fst=a := by
    dsimp only [h,v]
    rw [actual_late_history_project,actual_late_takeTape_project]
    rfl
  have hv := actual_late_takeTape_positive P K m hm [] w hw
  have hi := actual_literal_late_initial_invariant G Wh W d hr
  have hLen : ([] : List (IntegerAction W×OrderedArrival W V)).length+m≤Wh.K := by
    simpa using hm.trans hK
  have hInv := (actual_literal_late_physical_invariant_on_support G Wh T W d p hp hp1 m [] v
    hi hLen hv).2
  have hA := congrArg List.length hInv.1.aligned.2
  simp only [List.length_map] at hA
  change (ordinalFromCounts (h.map Prod.fst)).queue.length=(active S.state.queue).length at hA
  rw [ha] at hA
  refine ⟨hA.symm,?_⟩
  have hz : (orderedFineCursor G T W []).state.roots.card=ordinalCountRestarts ([] : List (IntegerAction W)) := rfl
  have H := actual_late_root_inventory_along G Wh T W d p hp hp1 m [] v hi hLen hz hv
  dsimp only at H ⊢
  change S.state.roots.card=ordinalCountRestarts a
  exact H.trans (congrArg ordinalCountRestarts ha)

#print axioms actual_late_inventory_on_prefix
end
end JSP960.CriticalQuery.FixedSample

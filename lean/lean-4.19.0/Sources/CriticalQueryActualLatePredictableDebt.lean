module

public import CriticalQueryActualLatePredictableError
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def literalLateDebt (G : SimpleGraph V) [DecidableRel G.Adj]
    (D p0 b u e : ℝ) (C : CanonicalCursor V) : ℝ :=
  (b*u+e)*(C.state.processed.card:ℝ)+
    b*p0*scoreSum (fun y=>|degreeReal G y-D|) C.state.processed+
    b*(C.state.roots.card:ℝ)

theorem actual_late_pay_predictable_increment
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (hW : Wh.cap≤W+2) (hC : 0<Wh.cap)
    (D t b e : ℝ) (hN : 1<(Fintype.card V:ℝ)) (hD : 0<D) (ht : 0≤t) (hb : 0≤b)
    (hp : 0<D/((Fintype.card V:ℝ)-1)) (hp1 : D/((Fintype.card V:ℝ)-1)<1)
    (f : V→ℝ) (s : ℕ)
    (hPot : ∀ y,|finitePotential G ((Wh.r:ℝ)/Fintype.card V) f s y|≤b)
    (hRem : ∀ y,|(hostStep G ((Wh.r:ℝ)/Fintype.card V))^[s] f y|≤e)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) (z : OrderedArrival W V)
    (hi : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length<Wh.K)
    (ha : 0<(cappedIntegerReference (D/((Fintype.card V:ℝ)-1)) hp hp1 Wh.cap
      (literalReferenceRemaining Wh.r) (h.map Prod.fst)).mass a)
    (hz : 0<(orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a).mass z) :
    let N : ℝ := Fintype.card V
    let p := D/(N-1)
    let p0 := (Wh.r:ℝ)/N
    let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
      cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
    let U := actualLateFixedPredictableError N D t Wh.r Wh.K Wh.cap Wh.B
    |literalLateDeterministicError G T W p0 f s L h (a,z)|≤
      literalLateDebt G D p0 b U e (orderedFineCursor G T W ((a,z)::h))-
       literalLateDebt G D p0 b U e (orderedFineCursor G T W h) := by
  let N : ℝ := Fintype.card V
  let p := D/(N-1)
  let p0 := (Wh.r:ℝ)/N
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let U := actualLateFixedPredictableError N D t Wh.r Wh.K Wh.cap Wh.B
  let g := finitePotential G p0 f s
  let C := orderedFineCursor G T W h
  let C' := orderedCanonicalAdvance G W C z
  have hA := literal_reference_support_good Wh.r Wh.cap p hp hp1 (h.map Prod.fst) a ha
  have hF := pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0 h a hi.1 hA
    hK Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun _=>Nat.cast_nonneg _) Wh.hostSize
  change ordinalCountFeasible G C a 0 _ at hF
  change 0<(orderedCursorUpdate G W (canonicalArrival C) a).mass z at hz
  change |literalLateDeterministicError G T W p0 f s L h (a,z)|≤
    literalLateDebt G D p0 b U e C'-literalLateDebt G D p0 b U e C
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
      simp only [C',orderedCanonicalAdvance,hNow,eraseOrderArrival,canonicalAdvance,dite_eq_left hGood]
    have hxR : x∉C.state.roots := by
      intro hxR
      have huu : x∈actualUnseen G univ C.state.processed C.state.roots := hi.1.unseen ▸ hx
      exact (mem_sdiff.mp huu).2 (mem_union_left _ hxR)
    have hNow' : (orderedFineCursor G T W h).state.queue.current=[] := hNow
    unfold literalLateDeterministicError
    dsimp only
    rw [hNow',hC']
    simp only [literalLateDebt,actualRestart,card_insert_of_notMem hxR,Nat.cast_add,Nat.cast_one]
    exact (hPot x).trans_eq (by ring)
  · simp only [ordinalCountFeasible,hNow] at hF
  · simp only [ordinalCountFeasible,hNow] at hF
  · rename_i x xs k
    have htB := actual_late_deterministic_error_at_pop G Wh T W d hW hC D t b e hN hD ht hb hp hp1
      f s hPot hRem h k z x xs hNow hi hK ha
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
    have hxA : x∈oldActive C.state := by simp [oldActive,active,hNow]
    have hx : x∉C.state.processed := fun hh=>disjoint_left.mp hi.1.live.2.2.2.1 hxA hh
    have hS : C'.state=actualPop G C.state x (drawnOrderList k.val w) := hP
    rw [show literalLateDebt G D p0 b U e C'=
      (b*U+e)*((insert x C.state.processed).card:ℝ)+
        b*p0*scoreSum (fun y=>|degreeReal G y-D|) (insert x C.state.processed)+
        b*(C.state.roots.card:ℝ) by simp only [literalLateDebt,hS,actualPop]]
    have hS' : scoreSum (fun y=>|degreeReal G y-D|) (insert x C.state.processed)=
        |degreeReal G x-D|+scoreSum (fun y=>|degreeReal G y-D|) C.state.processed := by
      simp only [scoreSum,sum_insert hx]
    rw [hS',card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,literalLateDebt]
    dsimp only at htB
    exact htB.trans_eq (by ring)

#print axioms actual_late_pay_predictable_increment
end
end JSP960.CriticalQuery.FixedSample

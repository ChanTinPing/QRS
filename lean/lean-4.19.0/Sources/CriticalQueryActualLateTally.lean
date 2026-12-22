module

public import CriticalQueryActualLatePhysicalInvariant
public import CriticalQueryActualLatePotentialPop
@[expose] public section

/-! The signed processed tally uses the exact ordered physical rows.
The innovation is precisely the one in the previously proved
adaptive MGF. In particular we never condition it on future counts. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def literalLateTally (f g : V→ℝ) (C : CanonicalCursor V) : ℝ :=
  scoreSum f C.state.processed+queueWeight g C.state

def literalLateDeterministicError (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (p : ℝ) (f : V→ℝ) (s : ℕ)
    (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (h : List (IntegerAction W×OrderedArrival W V)) (z : IntegerAction W×OrderedArrival W V) : ℝ :=
  let g := finitePotential G p f s
  let C := orderedFineCursor G T W h
  match C.state.queue.current with
  | x::_ =>
    let B := hostHits G x C.state.unseen
    (liftedPrescribedCountMean (L (h.map Prod.fst))/(B.card:ℝ))*scoreSum g B-hostStep G p g x+
      (hostStep G p)^[s] f x
  | [] => match z.2 with
    | some (.inr x) => g x
    | _ => 0

theorem actual_literal_late_tally_step
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (b : ℝ) (f : V→ℝ) (s : ℕ)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) (z : OrderedArrival W V)
    (hi : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length<Wh.K)
    (ha : 0<(cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
      (h.map Prod.fst)).mass a)
    (hz : 0<(orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a).mass z) :
    let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
      cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
    let g := finitePotential G b f s
    haveI : DecidablePred (literalLateLiftGuard G Wh T W d) := Classical.decPred _
    literalLateTally f g (orderedFineCursor G T W ((a,z)::h))-
      literalLateTally f g (orderedFineCursor G T W h)=
      orderedGuardedPhysicalScore G T W g L (literalLateLiftGuard G Wh T W d) h (a,z)+
        literalLateDeterministicError G T W b f s L h (a,z) := by
  classical
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let g := finitePotential G b f s
  let C := orderedFineCursor G T W h
  let C' := orderedCanonicalAdvance G W C z
  have hGuard : literalLateLiftGuard G Wh T W d h := ⟨hK,hi.1,hi.2.1⟩
  have hA := literal_reference_support_good Wh.r Wh.cap p hp hp1 (h.map Prod.fst) a ha
  have hF := pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0 h a hi.1 hA
    hK Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun _=>Nat.cast_nonneg _) Wh.hostSize
  change ordinalCountFeasible G C a 0 _ at hF
  change 0<(orderedCursorUpdate G W (canonicalArrival C) a).mass z at hz
  dsimp only
  rw [orderedGuardedPhysicalScore,ite_eq_left hGuard]
  change literalLateTally f g C'-literalLateTally f g C=
    liftedCenteredPhysicalScore G W g (canonicalArrival C) (L (h.map Prod.fst)) (eraseOrderArrival z)+
      literalLateDeterministicError G T W b f s L h (a,z)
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
    have hEmpty : C.state.queue.next=[] := hi.1.live.2.2.2.2.2.2.2 hNow
    have hWeight : queueWeight g C.state=0 := by simp [queueWeight,active,hNow,hEmpty,FIFO.weight]
    have hNow' : (orderedFineCursor G T W h).state.queue.current=[] := hNow
    unfold literalLateDeterministicError
    dsimp only
    rw [hNow',hC',hArr]
    simp only [literalLateTally,liftedCenteredPhysicalScore,queueWeight_restart,hWeight,zero_add,add_zero]
    change scoreSum f C.state.processed+g x-scoreSum f C.state.processed=g x
    ring
  · simp only [ordinalCountFeasible,hNow] at hF
  · simp only [ordinalCountFeasible,hNow] at hF
  · rename_i x xs k
    have ht := actual_late_signed_potential_pop G T W h x xs hNow k z 0 _ hF hz
      (L (h.map Prod.fst)) b f s
    simp only [ordinalCountFeasible,hNow] at hF
    obtain ⟨hFit,hq,hLeft,_,_⟩:=hF
    have hArr : canonicalArrival C=.pop x C.state.unseen C.quota C.valid := by unfold canonicalArrival; rw [hNow]
    rw [hArr] at hz
    obtain ⟨w,rfl,hw⟩:=positive_fixed_pop_draw_supported G W x C.state.unseen C.quota C.valid k hFit z hz
    obtain ⟨hN,hLen,hSub⟩:=ordered_draw_admissible_geometry _ _ _ hw
    have hm : (drawnOrderFinset k.val w).card=k.val := by
      rw [drawnOrderFinset_eq_list,List.toFinset_card_of_nodup hN,hLen]
    have hFit' : let B := drawnOrderFinset k.val w
        B⊆hostHits G x C.state.unseen ∧ B.card≤C.quota ∧
          C.quota-B.card≤(C.state.unseen\hostHits G x C.state.unseen).card :=
      ⟨hSub,by rwa [hm],by rwa [hm]⟩
    have hP := ordered_canonical_update_pop G W C x xs k w hNow hFit'
    have hxA : x∈oldActive C.state := by simp [oldActive,active,hNow]
    have hx : x∉C.state.processed := fun hh=>disjoint_left.mp hi.1.live.2.2.2.1 hxA hh
    have hS : scoreSum f C'.state.processed=scoreSum f C.state.processed+f x := by
      change scoreSum f (orderedCanonicalAdvance G W C (orderedChildPayload k w)).state.processed=_
      rw [hP]
      simp [actualPop,scoreSum,sum_insert hx,add_comm]
    have hNow' : (orderedFineCursor G T W h).state.queue.current=x::xs := hNow
    unfold literalLateTally literalLateDeterministicError
    dsimp only
    rw [hNow',hS]
    dsimp only at ht
    change queueWeight g C'.state-queueWeight g C.state =
      liftedCenteredPhysicalScore G W g (canonicalArrival C) (L (h.map Prod.fst))
        (eraseOrderArrival (orderedChildPayload k w))+
      (liftedPrescribedCountMean (L (h.map Prod.fst))/((hostHits G x C.state.unseen).card:ℝ)*
        scoreSum g (hostHits G x C.state.unseen)-hostStep G b g x)-f x+
        (hostStep G b)^[s] f x at ht
    linarith only [ht]

#print axioms actual_literal_late_tally_step
end
end JSP960.CriticalQuery.FixedSample

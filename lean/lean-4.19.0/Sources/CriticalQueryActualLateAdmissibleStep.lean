module

public import CriticalQueryActualLatePhysicalInvariant
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

inductive LiteralLatePhysicalStep (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ)
    (S : LiveState V) : IntegerAction W → OrderedArrival W V → LiveState V → Prop
  | restart (x : V) : S.queue.current=[] → x∈S.unseen →
      LiteralLatePhysicalStep G W S none (some (.inr x)) (actualRestart S x)
  | pop (x : V) (xs : List V) (k : Fin (W+3)) (a : Path (Option V) k.val) :
      S.queue.current=x::xs →
      orderedDrawAdmissible (hostHits G x S.unseen) k.val a →
      LiteralLatePhysicalStep G W S (some k) (orderedChildPayload k a)
        (actualPop G S x (drawnOrderList k.val a))

theorem physical_late_positive_admissible_step
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (W : ℕ) (D L : ℝ) (h : List (IntegerAction W×OrderedArrival W V))
    (a : IntegerAction W) (z : OrderedArrival W V)
    (hF : ordinalCountFeasible G (orderedFineCursor G T W h) a D L)
    (hz : 0<(orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a).mass z) :
    LiteralLatePhysicalStep G W (orderedFineCursor G T W h).state a z
      (orderedFineCursor G T W ((a,z)::h)).state := by
  let C := orderedFineCursor G T W h
  let C' := orderedCanonicalAdvance G W C z
  change ordinalCountFeasible G C a D L at hF
  change 0<(orderedCursorUpdate G W (canonicalArrival C) a).mass z at hz
  change LiteralLatePhysicalStep G W C.state a z C'.state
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
    rw [hC']
    exact .restart x hNow hx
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
    change LiteralLatePhysicalStep G W C.state (some k) (orderedChildPayload k w)
      (orderedCanonicalAdvance G W C (orderedChildPayload k w)).state
    rw [hP]
    exact .pop x xs k w hNow hw

#print axioms physical_late_positive_admissible_step
end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryProtectedOrdinalProgress
@[expose] public section

/-! The two scalar registers are exactly the protected chains' latest
physical labels and exact number of outstanding designated births.
Moving one selected rank thus never depends on an abstract coupling. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
def ordinalPairView {F : AbstractOrdinalFIFO} {l r : ℕ}
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r)
    (k : ℕ) (labels : List V) (d : V) : PairArms V where
  left := labels.getD (L.vertex (ordinalChainPosition L k)) d
  right := labels.getD (R.vertex (ordinalChainPosition R k)) d
  leftSteps := l-ordinalChainProgress L k
  rightSteps := r-ordinalChainProgress R k

omit [Fintype V] [DecidableEq V] in
theorem ordinal_chain_position_sticky {F : AbstractOrdinalFIFO} {l : ℕ}
    (L : OrdinalAncestryChain F l) (old born : List V) (d : V)
    (a b : ℕ) (hA : a=old.length) (hStart : L.vertex 0 < a)
    (h : ordinalChainProgress L b=ordinalChainProgress L a) :
    (old++born).getD (L.vertex (ordinalChainPosition L b)) d=
      old.getD (L.vertex (ordinalChainPosition L a)) d := by
  have he : ordinalChainPosition L b=ordinalChainPosition L a := Fin.ext h
  have hz := ordinal_chain_position_born L a hStart
  rw [he,List.getD_eq_getElem?_getD,List.getElem?_append_left (by rwa [←hA]),
    ←List.getD_eq_getElem?_getD]

omit [Fintype V] [DecidableEq V] in
theorem ordinal_pair_view_passive {F : AbstractOrdinalFIFO} {l r : ℕ}
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r)
    (old born : List V) (d : V) (a b : ℕ) (ha : a=old.length)
    (hLeft : L.vertex 0 < a) (hRight : R.vertex 0 < a)
    (hL : ordinalChainProgress L b=ordinalChainProgress L a)
    (hR : ordinalChainProgress R b=ordinalChainProgress R a) :
    ordinalPairView L R b (old++born) d=ordinalPairView L R a old d := by
  simp only [ordinalPairView,hL,hR,ordinal_chain_position_sticky L old born d a b ha hLeft hL,
    ordinal_chain_position_sticky R old born d a b ha hRight hR]

omit [Fintype V] [DecidableEq V] in
theorem ordinal_pair_view_step_unique {F : AbstractOrdinalFIFO} {l r : ℕ}
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r)
    (old born : List V) (d : V) (a b : ℕ) (ha : a=old.length)
    (hLeft : L.vertex 0 < a) (hRight : R.vertex 0 < a)
    (q : Sum (Fin l) (Fin r))
    (hq : a ≤ chainPairTail L R q ∧ chainPairTail L R q < b)
    (hu : ∀ j : Sum (Fin l) (Fin r), a ≤ chainPairTail L R j ∧ chainPairTail L R j < b→j=q) :
    let C := ordinalPairView L R a old d
    PairArms.focus C (chainPairOrientation q)=old.getD (chainPairHead L R q) d ∧
      0<PairArms.pending C (chainPairOrientation q) ∧
      ordinalPairView L R b (old++born) d=
        C.reveal (some (chainPairOrientation q)) ((old++born).getD (chainPairTail L R q) d) := by
  have hab := hq.1.trans hq.2.le
  cases q with
  | inl i =>
    obtain ⟨hLa,hLb⟩:=chain_progress_advance_the_selected L a b i hq.1 hq.2
      (fun j hj=>Sum.inl.inj (hu (.inl j) hj))
    have hRa := chain_progress_unchanged_of_no_new R a b hab
      (fun j hj=>by cases hu (.inr j) hj)
    have hPosA : ordinalChainPosition L a=i.castSucc := Fin.ext hLa
    have hPosB : ordinalChainPosition L b=i.succ := Fin.ext hLb
    simp only [ordinalPairView,PairArms.focus,PairArms.pending,PairArms.reveal,chainPairOrientation,
      chainPairHead,chainPairTail,hPosA,hPosB,hLa,hLb,Bool.false_eq_true,ite_false]
    refine ⟨trivial, by omega,?_⟩
    rw [ordinal_chain_position_sticky R old born d a b ha hRight hRa,hRa]
    congr 1
  | inr i =>
    obtain ⟨hRa,hRb⟩:=chain_progress_advance_the_selected R a b i hq.1 hq.2
      (fun j hj=>Sum.inr.inj (hu (.inr j) hj))
    have hLa := chain_progress_unchanged_of_no_new L a b hab
      (fun j hj=>by cases hu (.inl j) hj)
    have hPosA : ordinalChainPosition R a=i.castSucc := Fin.ext hRa
    have hPosB : ordinalChainPosition R b=i.succ := Fin.ext hRb
    simp only [ordinalPairView,PairArms.focus,PairArms.pending,PairArms.reveal,chainPairOrientation,
      chainPairHead,chainPairTail,hPosA,hPosB,hRa,hRb,ite_true]
    refine ⟨trivial, by omega,?_⟩
    rw [ordinal_chain_position_sticky L old born d a b ha hLeft hLa,hLa]
    congr 1

theorem ordinal_pair_pop_step_exact
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (T : CanonicalCursor V)
    (x : V) (xs : List V) (m : Fin (W+3)) (w : Path (Option V) m.val)
    (hOld : T.state.queue.current=x::xs)
    (hDraw : orderedDrawAdmissible (hostHits G x T.state.unseen) m.val w)
    (hFit : m.val≤(hostHits G x T.state.unseen).card)
    (h : List (IntegerAction W×OrderedArrival W V)) (d : V)
    (future : List (IntegerAction W))
    {l r : ℕ}
    (L : OrdinalAncestryChain (ordinalFromCounts (future++some m::h.map Prod.fst)) l)
    (R : OrdinalAncestryChain (ordinalFromCounts (future++some m::h.map Prod.fst)) r)
    (hDisj : ∀ i j,L.vertex i≠R.vertex j)
    (D loss : ℝ)
    (hRoom : D≤((neighbors G x).card:ℝ))
    (hLoss : ((neighbors G x).card:ℝ)-((hostHits G x T.state.unseen).card:ℝ)≤loss)
    (hAl : let A:=ordinalFromCounts (h.map Prod.fst)
           let B:=chronologicalOrderedBirths h
           A.known=B.length ∧ A.queue.map (fun j=>B.getD j d)=active T.state.queue)
    (hL : L.vertex 0 < (ordinalFromCounts (h.map Prod.fst)).known)
    (hR : R.vertex 0 < (ordinalFromCounts (h.map Prod.fst)).known) :
    let A := ordinalFromCounts (h.map Prod.fst)
    let h' := (some m,orderedChildPayload m w)::h
    let C := ordinalPairView L R A.known (chronologicalOrderedBirths h) d
    let j := ordinalPairSchedule L R (h.map Prod.fst) (some m)
    pairRankArrival C (pairPhysicalSlot G (canonicalArrival T) (some m) C j D loss) d
        (orderedChildPayload m w)=
      ordinalPairView L R (ordinalStep A (some m)).known (chronologicalOrderedBirths h') d := by
  dsimp only
  let A := ordinalFromCounts (h.map Prod.fst)
  let H := chronologicalOrderedBirths h
  let a : IntegerAction W := some m
  let C := ordinalPairView L R A.known H d
  have hAl' : A.known=H.length := hAl.1
  have hab : A.known≤(ordinalStep A a).known := by simp [a,ordinalStep]
  by_cases hs : ∃ q,chainPairTail L R q∈ordinalBirthIndices A a
  · obtain ⟨q,hq⟩ := hs
    have hu := fun q' hq'=>disjoint_chain_pair_unique_row (h.map Prod.fst) future a L R hDisj q' q hq' hq
    have hJ := ordinal_pair_schedule_reads_exact_rank (h.map Prod.fst) future a L R hDisj q hq
    rw [hJ]
    obtain ⟨_,_,hPa⟩ := disjoint_chain_pair_row_is_pop (h.map Prod.fst) future a L R q hq
    have H1 := ordinal_pair_view_step_unique L R H (drawnOrderList m.val w) d A.known
      (ordinalStep A a).known hAl' hL hR q
      ((ordinal_birth_indices_interval A a _).mp hq)
      (fun t ht=>hu t ((ordinal_birth_indices_interval A a _).mpr ht))
    have HH := ordered_pair_target_chronological_birth G W T x xs m w hOld hDraw hFit h d C
      (chainPairOrientation q) D loss H1.2.1 hRoom hLoss (chainPairTail L R q) hAl hq
      ⟨chainPairHead L R q,hPa,H1.1⟩
    exact HH.2.trans H1.2.2.symm
  · have hj : ordinalPairSchedule L R (h.map Prod.fst) a=none := by
      unfold ordinalPairSchedule
      exact dite_eq_right hs
    have hAct : canonicalArrival T=.pop x T.state.unseen T.quota T.valid := by
      unfold canonicalArrival
      rw [hOld]
    rw [hj,hAct]
    simp only [pairPhysicalSlot,pairRankArrival]
    have hLa := chain_progress_unchanged_of_no_new L A.known (ordinalStep A a).known hab
      (fun j hj=>hs ⟨.inl j,(ordinal_birth_indices_interval A a _).mpr hj⟩)
    have hRa := chain_progress_unchanged_of_no_new R A.known (ordinalStep A a).known hab
      (fun j hj=>hs ⟨.inr j,(ordinal_birth_indices_interval A a _).mpr hj⟩)
    exact (ordinal_pair_view_passive L R H (drawnOrderList m.val w) d A.known (ordinalStep A a).known
      hAl' hL hR hLa hRa).symm

#print axioms ordinal_pair_pop_step_exact
end
end JSP960.CriticalQuery.FixedSample

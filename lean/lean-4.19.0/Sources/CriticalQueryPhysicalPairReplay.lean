module

public import CriticalQueryPhysicalPairOrdinalStep
public import CriticalQueryPhysicalPairRawRate
@[expose] public section

/-! A supported physical count replay can be certified row by row.
Under that deterministic certificate the gated registers track the
two frozen ordinal paths all the way to their literal endpoints. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pairPhysicalSlot_empty {W : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (act : ArrivalAction V) (a : IntegerAction W) (C : PairArms V) (D loss : ℝ) :
    pairPhysicalSlot G act a C none D loss=none := by
  cases act <;> cases a <;> rfl

theorem pairPhysicalSlot_at_restart {W : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (act : ArrivalAction V) (C : PairArms V) (j : Option (Bool×ℕ)) (D loss : ℝ) :
    pairPhysicalSlot G act (none : IntegerAction W) C j D loss=none := by
  cases act <;> rfl

omit [Fintype V] [DecidableEq V] in
theorem ordinal_chain_progress_at_full_path {F : AbstractOrdinalFIFO} {m : ℕ}
    (L : OrdinalAncestryChain F m) (k : ℕ) (hk : L.vertex (Fin.last m) < k) :
    ordinalChainProgress L k=m := by
  unfold ordinalChainProgress
  have he : ((univ : Finset (Fin m)).filter (fun j=>L.vertex j.succ < k))=univ := by
    apply filter_true_of_mem
    intro j _
    have hJ : j.succ≤Fin.last m := by change j.val+1≤m; exact j.isLt
    exact (L.strictly.monotone hJ).trans_lt hk
  rw [he,card_univ,Fintype.card_fin]

omit [Fintype V] [DecidableEq V] in
theorem ordinal_pair_full_path_view {F : AbstractOrdinalFIFO} {l r : ℕ}
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r)
    (k : ℕ) (labels : List V) (d : V)
    (hL : L.vertex (Fin.last l) < k) (hR : R.vertex (Fin.last r) < k) :
    ordinalPairView L R k labels d=
      ⟨labels.getD (L.vertex (Fin.last l)) d,labels.getD (R.vertex (Fin.last r)) d,0,0⟩ := by
  have tL := ordinal_chain_progress_at_full_path L k hL
  have tR := ordinal_chain_progress_at_full_path R k hR
  have eL : ordinalChainPosition L k=Fin.last l := Fin.ext tL
  have eR : ordinalChainPosition R k=Fin.last r := Fin.ext tR
  simp only [ordinalPairView,eL,eR,tL,tR,Nat.sub_self]

omit [Fintype V] [DecidableEq V] in
theorem ordinal_pair_root_step_passive {W : ℕ} (past future : List (IntegerAction W)) {l r : ℕ}
    (L : OrdinalAncestryChain (ordinalFromCounts (future++none::past)) l)
    (R : OrdinalAncestryChain (ordinalFromCounts (future++none::past)) r)
    (old : List V) (x d : V) (hOld : (ordinalFromCounts past).known=old.length)
    (hL : L.vertex 0 < (ordinalFromCounts past).known)
    (hR : R.vertex 0 < (ordinalFromCounts past).known) :
    ordinalPairView L R (ordinalFromCounts (none::past)).known (old++[x]) d=
      ordinalPairView L R (ordinalFromCounts past).known old d := by
  let a := (ordinalFromCounts past).known
  let b := (ordinalFromCounts (none::past)).known
  have hab : a≤b := Nat.le_succ _
  have hn (q : Sum (Fin l) (Fin r)) : ¬(a≤chainPairTail L R q ∧ chainPairTail L R q < b) := by
    intro H
    have hNew : chainPairTail L R q∈ordinalBirthIndices (ordinalFromCounts past) none :=
      (ordinal_birth_indices_interval _ _ _).mpr H
    obtain ⟨_,hv,_⟩:=disjoint_chain_pair_row_is_pop past future none L R q hNew
    cases hv
  have hLa := chain_progress_unchanged_of_no_new L a b hab (fun j hj=>hn (.inl j) hj)
  have hRa := chain_progress_unchanged_of_no_new R a b hab (fun j hj=>hn (.inr j) hj)
  exact ordinal_pair_view_passive L R old [x] d a b hOld hL hR hLa hRa

inductive PairOrdinalPhysicalRow
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (d : V) (D loss : ℝ) (h : List (IntegerAction W×OrderedArrival W V)) :
      IntegerAction W → OrderedArrival W V → Prop where
  | root (x : V)
      (hAligned : (ordinalFromCounts (h.map Prod.fst)).known=(chronologicalOrderedBirths h).length) :
      PairOrdinalPhysicalRow G T W d D loss h none (some (.inr x))
  | pop (x : V) (xs : List V) (m : Fin (W+3)) (w : Path (Option V) m.val)
      (hOld : (orderedFineCursor G T W h).state.queue.current=x::xs)
      (hDraw : orderedDrawAdmissible (hostHits G x (orderedFineCursor G T W h).state.unseen) m.val w)
      (hFit : m.val≤(hostHits G x (orderedFineCursor G T W h).state.unseen).card)
      (hRoom : D≤((neighbors G x).card:ℝ))
      (hLoss : ((neighbors G x).card:ℝ)-((hostHits G x (orderedFineCursor G T W h).state.unseen).card:ℝ)≤loss)
      (hAl : let A:=ordinalFromCounts (h.map Prod.fst)
             let B:=chronologicalOrderedBirths h
             A.known=B.length ∧ A.queue.map (fun j=>B.getD j d)=active (orderedFineCursor G T W h).state.queue) :
      PairOrdinalPhysicalRow G T W d D loss h (some m) (orderedChildPayload m w)

theorem ordinal_from_counts_known_never_decreases {W : ℕ}
    (past : List (IntegerAction W)) (a : IntegerAction W) :
    (ordinalFromCounts past).known≤(ordinalFromCounts (a::past)).known := by
  cases a <;> simp [ordinalFromCounts,ordinalStep]

theorem ordinal_pair_physical_row_certificate
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (d : V) (D loss : ℝ) (h : List (IntegerAction W×OrderedArrival W V))
    (a : IntegerAction W) (z : OrderedArrival W V)
    {F : AbstractOrdinalFIFO} {l r : ℕ}
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r)
    (hDisj : ∀ i j,L.vertex i≠R.vertex j) (future : List (IntegerAction W))
    (hF : F=ordinalFromCounts (future++a::h.map Prod.fst))
    (hL : L.vertex 0 < (ordinalFromCounts (h.map Prod.fst)).known)
    (hR : R.vertex 0 < (ordinalFromCounts (h.map Prod.fst)).known)
    (hOK : PairOrdinalPhysicalRow G T W d D loss h a z) :
    let p := h.map Prod.fst
    let C := ordinalPairView L R (ordinalFromCounts p).known (chronologicalOrderedBirths h) d
    let act := canonicalArrival (orderedFineCursor G T W h)
    pairRankArrival C (pairPhysicalSlot G act a C (ordinalPairSchedule L R p a) D loss) d z =
      ordinalPairView L R (ordinalFromCounts (a::p)).known (chronologicalOrderedBirths ((a,z)::h)) d := by
  subst F
  cases hOK with
  | root x ha =>
    dsimp only
    rw [pairPhysicalSlot_at_restart]
    exact (ordinal_pair_root_step_passive (h.map Prod.fst) future L R (chronologicalOrderedBirths h)
      x d ha hL hR).symm
  | pop x xs m w hOld hDraw hFit hRoom hLoss hAl =>
    exact ordinal_pair_pop_step_exact G W (orderedFineCursor G T W h) x xs m w hOld hDraw
      hFit h d future L R hDisj D loss hRoom hLoss hAl hL hR

def fixedPairReplayCertified (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W : ℕ) (d : V) (D loss : ℝ) :
    (n : ℕ)→List (IntegerAction W×OrderedArrival W V)→
      Path (IntegerAction W) n→Path (OrderedArrival W V) n→Prop
  | 0,_,_,_ => True
  | n+1,h,a,z => PairOrdinalPhysicalRow G T W d D loss h a.1 z.1 ∧
      fixedPairReplayCertified G T W d D loss n ((a.1,z.1)::h) a.2 z.2

theorem finalHistory_append_old {Z : Type*} (n : ℕ) (h k : List Z) (z : Path Z n) :
    finalHistory n (h++k) z=finalHistory n h z++k := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => exact ih (z.1::h) z.2

theorem finalHistory_zipped_counts {I Z : Type*} (n : ℕ) (h : List (I×Z))
    (a : Path I n) (z : Path Z n) :
    (finalHistory n h (zipCountLabels n a z)).map Prod.fst = finalHistory n (h.map Prod.fst) a := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => exact ih ((a.1,z.1)::h) a.2 z.2

theorem fixed_pair_replay_protected_view
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (A : PairArms V) (d : V) (D loss : ℝ)
    {F : AbstractOrdinalFIFO} {l r : ℕ}
    (L : OrdinalAncestryChain F l) (R : OrdinalAncestryChain F r)
    (hDisj : ∀ i j,L.vertex i≠R.vertex j) (cut : ℕ)
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (a : Path (IntegerAction W) n) (z : Path (OrderedArrival W V) n)
    (hF : F=ordinalFromCounts (finalHistory n (h.map Prod.fst) a))
    (hCut : cut≤h.length)
    (hL : L.vertex 0 < (ordinalFromCounts (h.map Prod.fst)).known)
    (hR : R.vertex 0 < (ordinalFromCounts (h.map Prod.fst)).known)
    (hOK : fixedPairReplayCertified G T W d D loss n h a z)
    (hInit : protectedPairHistory G T W A
      (fun p a=>if cut≤p.length then ordinalPairSchedule L R p a else none) d D loss h =
        ordinalPairView L R (ordinalFromCounts (h.map Prod.fst)).known (chronologicalOrderedBirths h) d) :
    let h' := finalHistory n h (zipCountLabels n a z)
    protectedPairHistory G T W A
      (fun p a=>if cut≤p.length then ordinalPairSchedule L R p a else none) d D loss h' =
        ordinalPairView L R F.known (chronologicalOrderedBirths h') d := by
  induction n generalizing h with
  | zero =>
    dsimp only [finalHistory] at hF ⊢
    subst F
    exact hInit
  | succ n ih =>
    have hAct := hOK.1
    have hNext := hOK.2
    let future := finalHistory n ([] : List (IntegerAction W)) a.2
    have hCount : F=ordinalFromCounts (future++a.1::h.map Prod.fst) := by
      rw [hF]
      change ordinalFromCounts (finalHistory n (a.1::h.map Prod.fst) a.2)=_
      rw [←finalHistory_append_old n [] (a.1::h.map Prod.fst) a.2,List.nil_append]
    have hS := ordinal_pair_physical_row_certificate G T W d D loss h a.1 z.1
      L R hDisj future hCount hL hR hAct
    have hF' : F=ordinalFromCounts (finalHistory n (((a.1,z.1)::h).map Prod.fst) a.2) := hF
    have hCut' : cut≤((a.1,z.1)::h).length := hCut.trans (Nat.le_succ _)
    have hL' : L.vertex 0 < (ordinalFromCounts (((a.1,z.1)::h).map Prod.fst)).known :=
      hL.trans_le (ordinal_from_counts_known_never_decreases (h.map Prod.fst) a.1)
    have hR' : R.vertex 0 < (ordinalFromCounts (((a.1,z.1)::h).map Prod.fst)).known :=
      hR.trans_le (ordinal_from_counts_known_never_decreases (h.map Prod.fst) a.1)
    have hBoot : protectedPairHistory G T W A
        (fun p a=>if cut≤p.length then ordinalPairSchedule L R p a else none) d D loss ((a.1,z.1)::h) =
        ordinalPairView L R (ordinalFromCounts (((a.1,z.1)::h).map Prod.fst)).known
          (chronologicalOrderedBirths ((a.1,z.1)::h)) d := by
      have hCutMap : cut≤(h.map Prod.fst).length := by simpa only [List.length_map] using hCut
      simp only [protectedPairHistory,hInit,ite_eq_left hCutMap]
      exact hS
    exact ih ((a.1,z.1)::h) a.2 z.2 hF' hCut' hL' hR' hNext hBoot

#print axioms fixed_pair_replay_protected_view
end
end JSP960.CriticalQuery.FixedSample

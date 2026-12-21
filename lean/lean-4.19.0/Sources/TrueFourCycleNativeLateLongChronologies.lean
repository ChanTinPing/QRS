module

public import TrueFourCycleNativeLateChainInterleavings
@[expose] public section

/-! A fixed decoded long chart carries one chain per old phase,
one per old ordinary word, two for the fresh named legs and one
for the fresh private suffix. This combinatorial lemma pays a
bounded alphabet, with no factorial of histories. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 5800000 in
theorem fixed_mixed_late_chart_bound_of_ordered_chambers
    {Y J A N K : Type*} [MeasurableSpace Y]
    [Fintype J] [Fintype A] [Fintype N] [Fintype K]
    {M : Type*} [Fintype M] {m : ℕ}
    (ix : ((A⊕J)⊕(N⊕K))≃Fin m)
    (oldNamedPhase : A→Fin 6) (oldPrivateOwner : J→M) (newNamedLeg : N→Bool)
    (rankA : A→ℕ) (rankJ : J→ℕ) (rankN : N→ℕ) (rankK : K→ℕ)
    (hA : ∀ i j,oldNamedPhase i=oldNamedPhase j → rankA i=rankA j → i=j)
    (hJ : ∀ i j,oldPrivateOwner i=oldPrivateOwner j → rankJ i=rankJ j → i=j)
    (hN : ∀ i j,newNamedLeg i=newNamedLeg j → rankN i=rankN j → i=j)
    (hK : Function.Injective rankK)
    (μ : Measure Y) (E : Set Y)
    (clock : Y→((A⊕J)⊕(N⊕K))→ℝ)
    (hinj : ∀ y∈E,Function.Injective (clock y))
    (hAord : ∀ y∈E,∀ i j,oldNamedPhase i=oldNamedPhase j →
      rankA i < rankA j → clock y (.inl (.inl j))<clock y (.inl (.inl i)))
    (hJord : ∀ y∈E,∀ i j,oldPrivateOwner i=oldPrivateOwner j →
      rankJ i < rankJ j → clock y (.inl (.inr j))<clock y (.inl (.inr i)))
    (hNord : ∀ y∈E,∀ i j,newNamedLeg i=newNamedLeg j →
      rankN i < rankN j → clock y (.inr (.inl j))<clock y (.inr (.inl i)))
    (hKord : ∀ y∈E,∀ i j,rankK i < rankK j → clock y (.inr (.inr j))<clock y (.inr (.inr i)))
    (bound : ℝ≥0∞)
    (hCell : ∀ ord : ((A⊕J)⊕(N⊕K))≃Fin m,
      μ (E∩{y | StrictMono (clock y∘ord.symm)})≤bound) :
    μ E≤((9+(Fintype.card M : ℝ≥0∞))^m)*bound := by
  classical
  let d (i : (A⊕J)⊕(N⊕K)) : (Fin 6⊕M)⊕(Bool⊕Unit) :=
    Sum.elim (fun x=>.inl (x.map oldNamedPhase oldPrivateOwner))
      (fun x=>.inr (x.map newNamedLeg (fun _=>()))) i
  let n (i : (A⊕J)⊕(N⊕K)) := Sum.elim (Sum.elim rankA rankJ) (Sum.elim rankN rankK) i
  let c := Finset.univ.sup n
  have hBound (i : (A⊕J)⊕(N⊕K)) : n i≤c := Finset.le_sup (f:=n) (Finset.mem_univ i)
  have hRank (i j : (A⊕J)⊕(N⊕K)) (hd : d i=d j) (hn : n i=n j) : i=j := by
    rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
      simp only [d,n,Sum.elim_inl,Sum.elim_inr,Sum.map_inl,Sum.map_inr,
        Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at hd hn ⊢
    · exact hA i j hd hn
    · exact hJ i j hd hn
    · exact hN i j hd hn
    · exact hK hn
  have hClock (y) (hy : y∈E) (i j : (A⊕J)⊕(N⊕K)) (hd : d i=d j)
      (hn : n i<n j) : clock y j<clock y i := by
    rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
      simp only [d,n,Sum.elim_inl,Sum.elim_inr,Sum.map_inl,Sum.map_inr,
        Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at hd hn
    · exact hAord y hy i j hd hn
    · exact hJord y hy i j hd hn
    · exact hNord y hy i j hd hn
    · exact hKord y hy i j hn
  let color := d∘ix.symm
  let rank (i : Fin m) := c-n (ix.symm i)
  have hEq (i j : Fin m) (hd : color i=color j) (hr : rank i=rank j) : i=j := by
    have hi := hBound (ix.symm i)
    have hj := hBound (ix.symm j)
    change c-n (ix.symm i)=c-n (ix.symm j) at hr
    exact ix.symm.injective (hRank _ _ hd (by omega))
  obtain ⟨word,hWord,hOrder⟩ := fixed_rank_chain_words color rank hEq
  have hMass := measure_paid_event_with_fixed_chain_chronologies color word hWord μ E
    (fun y=>clock y∘ix.symm) (fun y hy=>(hinj y hy).comp ix.symm.injective)
    (by
      intro y hy j
      apply List.pairwise_iff_get.mpr
      intro i k hik
      let a := (word j).get i
      let b := (word j).get k
      have hR : rank a<rank b := List.pairwise_iff_get.mp (hOrder j) i k hik
      have hS : color a=color b :=
        ((hWord j a).mp (List.get_mem _ _)).trans ((hWord j b).mp (List.get_mem _ _)).symm
      have ha := hBound (ix.symm a)
      have hb := hBound (ix.symm b)
      change c-n (ix.symm a)<c-n (ix.symm b) at hR
      exact hClock y hy (ix.symm b) (ix.symm a) hS.symm (by omega))
    bound (fun σ=>hCell (ix.trans σ.val.symm))
  convert hMass using 2
  simp [Fintype.card_sum,Nat.cast_add,Nat.cast_ofNat,add_assoc,add_comm,add_left_comm]

end
end JSP960.TrueFourCycle


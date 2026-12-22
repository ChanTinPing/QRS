module

public import CriticalQueryActualCanonicalRareTail
@[expose] public section

/-! The historical-repeat square alone never needs an active-width
bound. This is useful while bootstrapping that very width estimate. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_canonical_old_square_no_width
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hr : r≤(univ : Finset V).card)
    (K D M : ℕ) (hKr : K≤r) (hGap : K*(D+1)<Fintype.card V)
    (x0 : V) (B b : ℝ) (hB : 0≤B) (hb : 0<b)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤B)
    (hD : ∀ x,(hostHits G x (univ : Finset V)).card≤D) :
    let T := initCanonical (univ : Finset V) r hr
    let N := (Fintype.card V:ℝ)
    let H := N-(K:ℝ)*((D:ℝ)+1)
    let Q := (r:ℝ)/H
    let a := max (B*Q) ((D:ℝ)/H)
    let L := canonicalPathLaw G T K []
    let old := fun tr=>∑ i∈range K,actualCursorOldSquare G univ (truePathCursor G T K tr i)
    probability L (fun tr=>b<old tr)≤N*expCoeff ((D:ℝ)*(r/N)) M+
      (Q^2*((K:ℝ)*B)*((K:ℝ)*(M.choose 3:ℝ)+N*expCoeff ((K:ℝ)*a) 3))/b := by
  classical
  dsimp only
  let P : Finset V := univ
  let T := initCanonical P r hr
  let N : ℝ := Fintype.card V
  let H : ℝ := N-(K:ℝ)*((D:ℝ)+1)
  let Q : ℝ := (r:ℝ)/H
  let a : ℝ := max (B*Q) ((D:ℝ)/H)
  let L := canonicalPathLaw G T K []
  let old := fun tr=>∑ i∈range K,actualCursorOldSquare G P (truePathCursor G T K tr i)
  let sampleOK := fun tr=>∃ S,0<(jointSampleCanonical G P r hr K).mass (S,tr) ∧
    ∀ w∈P,(S∩hostHits G w P).card<M
  let good := fun w hist=>ActionBudget G w B a (canonicalSchedule G T hist)
  have hH : 0<H := by dsimp [H,N]; exact sub_pos.mpr (by exact_mod_cast hGap)
  have hQ0 : 0≤Q := div_nonneg (Nat.cast_nonneg _) hH.le
  have ha : 0≤a := (mul_nonneg hB hQ0).trans (le_max_left _ _)
  have hBad : probability L (fun tr=>¬sampleOK tr)≤N*expCoeff ((D:ℝ)*(r/N)) M := by
    unfold L sampleOK
    have H := true_sample_degree_guard_transfers G P r hr K hKr M ((D:ℝ)*(r/N))
      (fun w _=>by
        simp only [P,card_univ]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD w))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    simpa only [P,card_univ] using H
  have hT := actual_old_square_tail G P (canonicalSchedule G T) good B a hB ha hCode
    (fun _ _ _ h=>h) K M [] x0 Q b hb sampleOK old ?_
  · rw [card_univ] at hT
    exact hT.trans (add_le_add_left hBad _)
  · intro tr hOK
    obtain ⟨S,hPos,hM⟩ := hOK
    obtain ⟨hS,C,hLast,hSame⟩ := true_joint_path_chronology G P r hr K hKr S tr hPos
    have hSub := (mem_powersetCard.mp hS).1
    have hState (i : ℕ) (hi : i≤K) : C.state i=(truePathCursor G T K tr i).state := by
      by_cases h : i<K
      · rw [truePathCursor,dite_eq_left h]
        exact (hSame ⟨i,h⟩).1
      · have he : i=K := by omega
        rw [he,truePathCursor,dite_eq_right (Nat.lt_irrefl K)]
        exact hLast
    have hMin (i : Fin K) : H≤((truePathCursor G T K tr i.val).state.unseen.card:ℝ) := by
      have hP := C.true_exposed_card_bound hSub i.val i.isLt.le D (fun x _=>hD x)
      unfold trueExposed at hP
      rw [hState _ i.isLt.le,card_univ] at hP
      dsimp only [H,N]
      apply sub_le_iff_le_add.mpr
      have hn : Fintype.card V ≤ (truePathCursor G T K tr i.val).state.unseen.card+K*(D+1) := by
        have hi := Nat.mul_le_mul_right (D+1) i.isLt.le
        omega
      exact_mod_cast hn
    have hQ (i : Fin K) : cursorQ (truePathCursor G T K tr i.val)≤Q := by
      let U := truePathCursor G T K tr i.val
      have hQt : U.quota=(S∩U.state.unseen).card := by
        simp only [U,truePathCursor,dite_eq_left i.isLt]
        exact (hSame i).2.1
      have hCL : U.quota≤r := by rw [hQt,←(mem_powersetCard.mp hS).2]; exact card_le_card inter_subset_left
      unfold cursorQ Q
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hCL) (hH.trans_le (hMin i)).le).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hH (hMin i))
    refine ⟨S,C,(fun i=>cursorQ (truePathCursor G T K tr i)),hSub,
      (fun w hw=>by
        have h := hM w hw
        rw [sampled_neighbor_recount G P S hSub] at h
        exact h.le),
      (fun i hi=>⟨by unfold cursorQ; positivity,hQ ⟨i,mem_range.mp (mem_filter.mp hi).1⟩⟩),
      (fun i=>(hSame i).2.2),?_,?_⟩
    · intro w hw hNot i
      change ActionBudget G w B a (canonicalSchedule G T (pathReadAt K [] tr i).1)
      let U := truePathCursor G T K tr i.val
      have hm : canonicalSchedule G T (pathReadAt K [] tr i).1=canonicalArrival U := by
        simp only [U,truePathCursor,dite_eq_left i.isLt,canonicalSchedule]
      rw [hm]
      cases hX : U.state.queue.current with
      | nil =>
        unfold canonicalArrival
        simp only [hX]
        split
        · have hDeg : ((hostHits G w U.state.unseen).card:ℝ)≤D :=
            (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ _)))).trans
              (Nat.cast_le.mpr (hD w))
          exact ((div_le_div_of_nonneg_right hDeg (hH.trans_le (hMin i)).le).trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hH (hMin i))).trans (le_max_right _ _)
        · trivial
      | cons x tail =>
        have hC := canonical_host_pop_head G C U i (hState _ i.isLt.le) x tail hX
        have hne : x≠w := by
          intro he
          have hProc := C.parent_processed_after x i.val hC.1
          rw [hC.2,he] at hProc
          exact hNot (C.processed_mono i.isLt (Nat.le_refl K) hProc)
        simp only [canonicalArrival,hX,ActionBudget]
        exact ⟨hne,hCode w x hne.symm,
          (mul_le_mul_of_nonneg_left (hQ i) hB).trans (le_max_left _ _)⟩
    · exact (actual_cursor_bills_are_chronology G P S C x0 T tr hSub hState).1.le

#print axioms actual_canonical_old_square_no_width
end
end JSP960.CriticalQuery.FixedSample

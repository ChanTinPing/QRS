module

public import CriticalQueryTrueJointChronology
public import CriticalQueryJointActualError
@[expose] public section

/-! The old-repeat square and the active linear clipping are functions
of the actual chronological scheduler. Their definitions do not choose
hidden sample completions. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def truePathCursor (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (K : ℕ) (tr : Path (Arrival (V:=V)) K) (i : ℕ) : CanonicalCursor V :=
  if hi : i<K then canonicalHistory G T (pathReadAt K [] tr ⟨i,hi⟩).1
  else canonicalHistory G T (finalHistory K [] tr)

def cursorQ (U : CanonicalCursor V) : ℝ := (U.quota:ℝ)/U.state.unseen.card

def actualCursorOldSquare (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    (U : CanonicalCursor V) : ℝ :=
  match U.state.queue.current with
  | [] => 0
  | x::_ => (cursorQ U*(oldHistoryLoss G P U.state.processed x:ℝ))^2

def actualCursorActiveClip (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V)
    (U : CanonicalCursor V) : ℝ :=
  match U.state.queue.current with
  | [] => 0
  | x::old =>
    let L := (old++U.state.queue.next).toFinset
    (((∑ z∈hostHits G x P,hitsNat G L z)- (allMarked G x U.state.unseen L).card:ℕ):ℝ)

omit [Fintype V] in
theorem actual_cursor_bills_are_chronology (G : SimpleGraph V) [DecidableRel G.Adj]
    (P S : Finset V) {K : ℕ} (C : TrueChronology G P S K) (x0 : V)
    (T : CanonicalCursor V) (tr : Path (Arrival (V:=V)) K)
    (hS : S⊆P) (hC : ∀ i≤K,C.state i=(truePathCursor G T K tr i).state) :
    (∑ i∈range K,actualCursorOldSquare G P (truePathCursor G T K tr i))=
      ∑ i∈C.popIndices,(cursorQ (truePathCursor G T K tr i)*(C.oldCount x0 i:ℝ))^2 ∧
    (∑ i∈range K,actualCursorActiveClip G P (truePathCursor G T K tr i))=
      ∑ i∈C.popIndices,(C.clippedOvercount x0 i:ℝ) := by
  have he (i : ℕ) (hi : i<K) :
      let U := truePathCursor G T K tr i
      actualCursorOldSquare G P U =
        (if active (C.state i).queue≠[] then
          (cursorQ U*(C.oldCount x0 i:ℝ))^2 else 0) ∧
      actualCursorActiveClip G P U=
        (if active (C.state i).queue≠[] then (C.clippedOvercount x0 i:ℝ) else 0) := by
    dsimp only
    let U := truePathCursor G T K tr i
    have hUC : C.state i=U.state := hC i hi.le
    cases hX : U.state.queue.current with
    | nil =>
      have hInv := C.invariant hS i hi.le
      have hNext : U.state.queue.next=[] := by
        rw [hUC] at hInv
        exact hInv.2.2.2.2.2.2.2 hX
      simp only [actualCursorOldSquare,actualCursorActiveClip,show
        (truePathCursor G T K tr i).state.queue.current=[] from hX,hUC,active,hX,hNext,List.nil_append,
        ne_eq,not_true_eq_false,if_false,and_self]
    | cons x old =>
      have hActive : active (C.state i).queue=x::(old++U.state.queue.next) := by
        rw [hUC]; simp [active,hX]
      have hx : C.parent x0 i=x := by simp [TrueChronology.parent,hActive]
      have hLive : C.liveTail i=(old++U.state.queue.next).toFinset := by
        simp [TrueChronology.liveTail,hActive]
      simp only [actualCursorOldSquare,actualCursorActiveClip,show
        (truePathCursor G T K tr i).state.queue.current=x::old from hX,hActive,List.cons_ne_nil,if_true]
      constructor
      · simp [oldCount,hUC,hx,U]
      · simp [clippedOvercount,hx,hLive,hUC,allMarked,U]
  rw [popIndices,sum_filter,sum_filter]
  exact ⟨sum_congr rfl (fun i hi=>(he i (mem_range.mp hi)).1),
      sum_congr rfl (fun i hi=>(he i (mem_range.mp hi)).2)⟩

#print axioms actual_cursor_bills_are_chronology

local instance (Q : Prop) : Decidable Q := Classical.propDecidable Q

theorem actual_canonical_joint_clipping_tail (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : r≤(univ : Finset V).card) (K W D M : ℕ) (hK : 0<K) (hKr : K≤r)
    (hGap : K*(D+1)<Fintype.card V) (x0 : V) (B bs bl : ℝ)
    (hB : 0≤B) (hbs : 0<bs) (hbl : 0<bl)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤B)
    (hD : ∀ x,(hostHits G x (univ : Finset V)).card≤D) :
    let T := initCanonical (univ : Finset V) r hr
    let N := (Fintype.card V:ℝ)
    let H := N-(K:ℝ)*((D:ℝ)+1)
    let Q := (r:ℝ)/H
    let a := max (B*Q) ((D:ℝ)/H)
    let Law := canonicalPathLaw G T K []
    let old := fun tr=>∑ i∈range K,actualCursorOldSquare G univ (truePathCursor G T K tr i)
    let live := fun tr=>Q*(∑ i∈range K,actualCursorActiveClip G univ (truePathCursor G T K tr i))
    let badW := fun tr=>∃ i≤K,W<(active (truePathCursor G T K tr i).state.queue).length
    probability Law (fun tr=>bs+bl<old tr+live tr)≤
      2*(probability Law badW+N*expCoeff ((D:ℝ)*(r/N)) M)+
      (Q^2*((K:ℝ)*B)*((K:ℝ)*(M.choose 3:ℝ)+N*expCoeff ((K:ℝ)*a) 3))/bs+
      (Q*(((K*(M*(M+2*M^2))):ℕ):ℝ)+Q*27*N*(2*(K:ℝ)^2*(W+1))*a^3)/bl := by
  dsimp only
  let P : Finset V := univ
  let T := initCanonical P r hr
  let N : ℝ := Fintype.card V
  let H : ℝ := N-(K:ℝ)*((D:ℝ)+1)
  let Q : ℝ := (r:ℝ)/H
  let a : ℝ := max (B*Q) ((D:ℝ)/H)
  let Law := canonicalPathLaw G T K []
  let old := fun tr=>∑ i∈range K,actualCursorOldSquare G P (truePathCursor G T K tr i)
  let live := fun tr=>Q*(∑ i∈range K,actualCursorActiveClip G P (truePathCursor G T K tr i))
  let widthOK := fun tr=>∀ i≤K,(active (truePathCursor G T K tr i).state.queue).length≤W
  let sampleOK := fun tr=>∃ S,0<(jointSampleCanonical G P r hr K).mass (S,tr) ∧
    ∀ w∈P,(S∩hostHits G w P).card<M
  let ok := fun tr=>widthOK tr ∧ sampleOK tr
  let good := fun w hist=>ActionBudget G w B a (canonicalSchedule G T hist)
  have hH : 0<H := by dsimp [H,N]; exact sub_pos.mpr (by exact_mod_cast hGap)
  have hQ0 : 0≤Q := div_nonneg (Nat.cast_nonneg _) hH.le
  have ha : 0≤a := (mul_nonneg hB hQ0).trans (le_max_left _ _)
  have hBadQ : probability Law (fun tr=>¬sampleOK tr)≤N*expCoeff ((D:ℝ)*(r/N)) M := by
    unfold Law sampleOK
    have H := true_sample_degree_guard_transfers G P r hr K hKr M ((D:ℝ)*(r/N))
      (fun w hw=>by
        simp only [P,card_univ]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hD w)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    simpa only [P,card_univ] using H
  have hTail := joint_active_old_error G P (canonicalSchedule G T) good B a hB ha hCode
    (fun _ _ _ h=>h) K W M hK [] x0 Q bs bl hQ0 hbs hbl ok old live ?_
  · rw [card_univ] at hTail
    have hBad : probability Law (fun tr=>¬ok tr) ≤
        probability Law (fun tr=>∃ i≤K,W<(active (truePathCursor G T K tr i).state.queue).length)
        +N*expCoeff ((D:ℝ)*(r/N)) M := by
      calc
        _ ≤ probability Law (fun tr=>¬widthOK tr ∨ ¬sampleOK tr) :=
          probability_mono _ _ _ (fun tr h=>not_and_or.mp h)
        _ ≤ probability Law (fun tr=>¬widthOK tr)+probability Law (fun tr=>¬sampleOK tr) :=
          probability_union_le _ _ _
        _ ≤ _ := by
          apply add_le_add _ hBadQ
          apply probability_mono
          intro tr htr
          simpa only [widthOK,not_forall,not_le,exists_prop] using htr
    exact hTail.trans (add_le_add_right (add_le_add_right
      (mul_le_mul_of_nonneg_left hBad (by norm_num : (0:ℝ)≤2)) _) _)
  · intro tr hOK
    obtain ⟨hWidth,S,hPos,hM⟩ := hOK
    obtain ⟨hS,C,hLast,hSame⟩ := true_joint_path_chronology G P r hr K hKr S tr hPos
    have hSub := (mem_powersetCard.mp hS).1
    have hState (i : ℕ) (hi : i≤K) : C.state i=(truePathCursor G T K tr i).state := by
      by_cases h : i<K
      · rw [truePathCursor,dif_pos h]
        exact (hSame ⟨i,h⟩).1
      · have hEq : i=K := by omega
        rw [hEq,truePathCursor,dif_neg (Nat.lt_irrefl K)]
        exact hLast
    have hWC (i : ℕ) (hi : i≤K) : (active (C.state i).queue).length≤W := by
      rw [hState i hi]
      exact hWidth i hi
    have hQ (i : Fin K) : cursorQ (truePathCursor G T K tr i.val)≤Q := by
      let U := truePathCursor G T K tr i.val
      have hQt : U.quota=(S∩U.state.unseen).card := by
        simp only [U,truePathCursor,dif_pos i.isLt]
        exact (hSame i).2.1
      have hq := real_cursor_rate_caps G S C U i (hState _ i.isLt.le) hQt W D
        (hState _ i.isLt.le ▸ hWC _ i.isLt.le) hD hGap 0
      simpa only [cursorQ,(mem_powersetCard.mp hS).2] using hq.1
    have hMin (i : Fin K) : H≤((truePathCursor G T K tr i.val).state.unseen.card:ℝ) := by
      have hE := C.true_coarse_live_rates hSub i.val i.isLt.le W D (hWC _ i.isLt.le) (fun x _=>hD x)
      rw [hState _ i.isLt.le,card_univ] at hE
      dsimp only [H,N]
      apply sub_le_iff_le_add.mpr
      have hNat : Fintype.card V ≤ (truePathCursor G T K tr i.val).state.unseen.card+K*(D+1) := by
        have hi := Nat.mul_le_mul_right (D+1) i.isLt.le
        omega
      exact_mod_cast hNat
    refine ⟨S,C,(fun i=>cursorQ (truePathCursor G T K tr i)),hSub,hWC,
      (fun w hw=>by
        have h := hM w hw
        rw [sampled_neighbor_recount G P S hSub] at h
        exact h.le),
      (fun i hi=>⟨by unfold cursorQ; positivity,hQ ⟨i,mem_range.mp (mem_filter.mp hi).1⟩⟩),
      (fun i=>(hSame i).2.2),?_,?_,?_⟩
    · intro w hw hNot i
      change ActionBudget G w B a (canonicalSchedule G T (pathReadAt K [] tr i).1)
      let U := truePathCursor G T K tr i.val
      have hm : canonicalSchedule G T (pathReadAt K [] tr i).1=canonicalArrival U := by
        simp only [U,truePathCursor,dif_pos i.isLt,canonicalSchedule]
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
    · exact mul_le_mul_of_nonneg_left
        (actual_cursor_bills_are_chronology G P S C x0 T tr hSub hState).2.le hQ0

#print axioms actual_canonical_joint_clipping_tail

end
end JSP960.CriticalQuery.FixedSample

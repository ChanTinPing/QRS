module

public import CriticalQueryActualScalarInnovation
public import CriticalQueryActualSignedTally
@[expose] public section

/-! Coarse true mean estimates already suffice to prevent the actual
active width from running away. This step uses no codegree cancellation,
no independent-edge reference, and no prior width cap. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_canonical_width_from_raw_drift
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {K r : ℕ}
    (C : TrueChronology G univ S K) (T : CanonicalCursor V) (tr : Path (Arrival (V:=V)) K)
    (hSize : S.card=r) (x0 : V) (Δ : ℕ) (D B M A E : ℝ)
    (hGap : K*(Δ+1)<Fintype.card V)
    (hD : 0≤D) (hB : 0≤B) (hM : 0≤M) (hA : 0≤A)
    (hDeg : ∀ x,(hostHits G x univ).card≤Δ)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤B)
    (hSample : ∀ x,((hostHits G x S).card:ℝ)≤M)
    (hCursor : ∀ i : Fin K,
      let U := truePathCursor G T K tr i.val
      C.state i.val=U.state ∧ U.quota=(S∩U.state.unseen).card)
    (hDegSum : ∑ x∈(C.state K).processed,|degreeReal G x-D|≤A)
    (hNoise : ∀ n≤K, |∑ i∈range n,(C.netOffspring i-
      (if i∈C.popIndices then actualCursorOffspringMean G (truePathCursor G T K tr i)-1 else 0))|≤E) :
    let N := (Fintype.card V:ℝ)
    let H := N-(K:ℝ)*((Δ:ℝ)+1)
    let u := (r:ℝ)/N
    let Q := (r:ℝ)/H
    let base := Q*A+(K:ℝ)*(Q*((K:ℝ)*B+M)+
      D*((K:ℝ)+u*((K:ℝ)*((Δ:ℝ)+1)))/H+|u*D-1|)
    (K:ℝ)*D/H≤1/4 →
      (C.finiteMaxWidth:ℝ)≤2+4*(E+base) ∧ ∀ n≤K,C.rootCount n≤2+4*(E+base) := by
  dsimp only
  intro hCoef
  let N : ℝ := Fintype.card V
  let F : ℝ := (K:ℝ)*((Δ:ℝ)+1)
  let H : ℝ := N-F
  let u := (r:ℝ)/N
  let Q := (r:ℝ)/H
  let A0 := Q*((K:ℝ)*B+M)+D*((K:ℝ)+u*F)/H+|u*D-1|
  let α := (K:ℝ)*D/H
  let base := Q*A+(K:ℝ)*A0
  have hH : 0<H := by dsimp [H,N,F]; exact sub_pos.mpr (by exact_mod_cast hGap)
  have hQ0 : 0≤Q := div_nonneg (Nat.cast_nonneg _) hH.le
  have hu : 0≤u := by dsimp [u,N]; positivity
  have hA0 : 0≤A0 := by dsimp only [A0,F]; positivity
  have hb0 : 0≤base := by dsimp only [base]; positivity
  have hLocal (i : ℕ) (hi : i∈C.popIndices) :
      let U := truePathCursor G T K tr i
      |actualCursorOffspringMean G U-1|≤
        Q*|degreeReal G (C.parent x0 i)-D|+A0+(D/H)*(C.finiteMaxWidth:ℝ) := by
    dsimp only
    let j : Fin K := ⟨i,mem_range.mp (mem_filter.mp hi).1⟩
    let U := truePathCursor G T K tr i
    have hCU : C.state i=U.state := (hCursor j).1
    have hQ' : U.quota=(S∩U.state.unseen).card := (hCursor j).2
    have hW : (active (C.state i).queue).length≤C.finiteMaxWidth :=
      le_sup (f:=fun i=>(active (C.state i).queue).length)
        (mem_range.mpr (j.isLt.trans (Nat.lt_succ_self _)))
    have hRate := real_cursor_rate_caps G S C U j hCU hQ' C.finiteMaxWidth Δ
      (hCU ▸ hW) hDeg hGap u
    have hqr : cursorQ U≤Q := by simpa only [cursorQ,hSize] using hRate.1
    have hqu : |cursorQ U-u|≤((K:ℝ)+(C.finiteMaxWidth:ℝ)+u*F)/H := by
      have he : (r:ℝ)/N-u=0 := sub_self _
      simpa only [cursorQ,hSize,show (Fintype.card V:ℝ)=N from rfl,F,he,abs_zero,zero_add] using hRate.2
    have h0 : 0≤cursorQ U := by unfold cursorQ; positivity
    cases hX : U.state.queue.current with
    | nil =>
      have hInv := C.invariant (subset_univ _) i j.isLt.le
      rw [hCU] at hInv
      have hn : U.state.queue.next=[] := hInv.2.2.2.2.2.2.2 hX
      have hh := (mem_filter.mp hi).2
      exact (hh (by simp [hCU,active,hX,hn])).elim
    | cons x old =>
      have hP : C.parent x0 i=x := by simp [parent,active,hCU,hX]
      have hLoss := true_missing_candidate_cap C (subset_univ _) x0 i hi B M hCode hB
        (by rw [hP]; exact hSample x)
      rw [hP,hCU] at hLoss
      let s := ((hostHits G x U.state.unseen).card:ℝ)
      have hSub : hostHits G x U.state.unseen⊆hostHits G x (univ : Finset V) :=
        filter_subset_filter _ (subset_univ _)
      have hS : s≤degreeReal G x := Nat.cast_le.mpr (card_le_card hSub)
      have hS' : degreeReal G x-s≤(K:ℝ)*B+M := by
        rw [card_sdiff_of_subset hSub,Nat.cast_sub (card_le_card hSub)] at hLoss
        exact hLoss
      have hBound : |s-D|≤|degreeReal G x-D|+((K:ℝ)*B+M) := by
        have he := abs_sub_le s (degreeReal G x) D
        rw [abs_of_nonpos (sub_nonpos.mpr hS),neg_sub,add_comm] at he
        exact he.trans (add_le_add_right hS' _)
      have he : cursorQ U*s-1=cursorQ U*(s-D)+D*(cursorQ U-u)+(u*D-1) := by ring
      rw [hP,show actualCursorOffspringMean G (truePathCursor G T K tr i)=cursorQ U*s by
        change actualCursorOffspringMean G U=_
        simp only [actualCursorOffspringMean,hX,s]]
      rw [he]
      have h1 : |cursorQ U*(s-D)|≤Q*|degreeReal G x-D|+Q*((K:ℝ)*B+M) := by
        rw [abs_mul,abs_of_nonneg h0,←mul_add]
        exact mul_le_mul hqr hBound (abs_nonneg _) hQ0
      have h2 : |D*(cursorQ U-u)|≤D*((K:ℝ)+u*F)/H+(D/H)*(C.finiteMaxWidth:ℝ) := by
        rw [abs_mul,abs_of_nonneg hD]
        apply (mul_le_mul_of_nonneg_left hqu hD).trans_eq
        ring
      have ht := (abs_add_le (cursorQ U*(s-D)+D*(cursorQ U-u)) (u*D-1)).trans
        (add_le_add_left (abs_add_le _ _) _)
      exact ht.trans (by dsimp only [A0]; linarith only [h1,h2])
  apply C.actual_queue_from_linear_feedback (subset_univ _)
    (fun i=>actualCursorOffspringMean G (truePathCursor G T K tr i)) base E α hb0
    (by dsimp only [α]; positivity) hCoef hNoise
  have hFilter : (range K).filter (fun i=>i∈C.popIndices)=C.popIndices := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right,fun hi=>⟨(mem_filter.mp hi).1,hi⟩⟩
  rw [←sum_filter,hFilter]
  have hS := sum_le_sum (s:=C.popIndices) (fun i hi=>hLocal i hi)
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hS
  have hc : C.popIndices.card≤K := by
    unfold popIndices
    exact (card_filter_le _ _).trans_eq (card_range K)
  have hParentSum :
      (∑ i∈C.popIndices,|degreeReal G (C.parent x0 i)-D|)≤A := by
    have hT := C.tally_processed_sum (subset_univ _) x0 (fun x=>|degreeReal G x-D|) K (Nat.le_refl _)
    unfold tallyMove at hT
    rw [←sum_filter,hFilter] at hT
    exact hT.trans_le hDegSum
  apply hS.trans
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hParentSum hQ0)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hA0))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _))
        (div_nonneg hD hH.le))).trans_eq
  dsimp only [base,α]
  ring

#print axioms actual_canonical_width_from_raw_drift
end
end JSP960.CriticalQuery.FixedSample

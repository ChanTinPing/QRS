module

public import CriticalQueryVisibleActualMeanSplit
public import CriticalQueryActualProcessedColumn
public import CriticalQueryActualShallowCohorts
@[expose] public section

/-! Explicit reduction of the true trace TV cost tail to smooth inputs.
The probability price of two genuine multiple-hit terms is already
evaluated; only the observable guard, the smooth mean remainder and the
signed slot error are left in the hypothesis/event. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem true_cost_tail_from_smooth_inputs
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hr : r≤(univ : Finset V).card)
    (J B W K D M : ℕ) (hK : 0<K) (hKr : K≤r) (hB : 0<B)
    (hGap : (K+1)*(D+1)≤Fintype.card V)
    (p u c C h d xs ys bs bl : ℝ) (hc : 0≤c) (hu : 0≤u) (hC : 0≤C) (hh : 0<h)
    (hd : 0≤d) (hbs : 0<bs) (hbl : 0<bl)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤C)
    (hDeg : ∀ x,(hostHits G x (univ : Finset V)).card≤D) (x0 : V)
    (ok : List (VisibleFIFOReport (Fin (J+1)) W)→Prop) :
    let T := initCanonical (univ : Finset V) r hr
    let Law := canonicalPathLaw G T K []
    let N := (Fintype.card V:ℝ)
    let H := N-(K:ℝ)*((D:ℝ)+1)
    let Q := (r:ℝ)/H
    let a := max (C*Q) ((D:ℝ)/H)
    let τ := max (5/h) 4
    let base := 8*((D:ℝ)/(H-D))+4*D*Q^2+(Q*(W:ℝ)*C+u*c*W)^2/h+2*d*c*W
    let target := (K:ℝ)*base+xs/h+2*Q*ys+τ*(bs+bl)
    let out := trueVisibleFIFOReadout G T W (rankBin J B)
    let cost := extraLatchedRawCost out ok (trueRankPoissonCost G T r J B W p u c C h)
    let old := fun tr=>∑ i∈range K,actualCursorOldSquare G univ (truePathCursor G T K tr i)
    let badW := fun tr=>∃ i≤K,W<(active (truePathCursor G T K tr i).state.queue).length
    let smooth := fun (tr : Path (Arrival (V:=V)) K)=>
      (∀ i : Fin K,ok (readHistory out (pathReadAt K [] tr i).1) ∧
        trueRankPoissonReadGuard G T r J B W p h (pathReadAt K [] tr i).1 ∧
        H≤((truePathCursor G T K tr i.val).state.unseen.card:ℝ) ∧
        cursorQ (truePathCursor G T K tr i.val)≤Q ∧
        |cursorQ (truePathCursor G T K tr i.val)-u|≤d ∧
        (active (truePathCursor G T K tr i.val).state.queue).length≤W) ∧
      (∑ i : Fin K,visibleRowMeanSquare G r p (truePathCursor G T K tr i.val))-5*old tr≤xs ∧
      (∑ i : Fin K,visibleRowSlotError G J B c (truePathCursor G T K tr i.val))≤ys
    probability Law (fun tr=>target<rawCostSum cost (finalHistory K [] tr))≤
      probability Law (fun tr=>¬smooth tr)+2*(probability Law badW+N*expCoeff ((D:ℝ)*(r/N)) M)+
      (Q^2*((K:ℝ)*C)*((K:ℝ)*(M.choose 3:ℝ)+N*expCoeff ((K:ℝ)*a) 3))/bs+
      (Q*(((K*(M*(M+2*M^2))):ℕ):ℝ)+Q*27*N*(2*(K:ℝ)^2*(W+1))*a^3)/bl := by
  dsimp only
  let T := initCanonical (univ : Finset V) r hr
  let Law := canonicalPathLaw G T K []
  let N : ℝ := Fintype.card V
  let H : ℝ := N-(K:ℝ)*((D:ℝ)+1)
  let Q : ℝ := (r:ℝ)/H
  let a := max (C*Q) ((D:ℝ)/H)
  let τ := max (5/h) 4
  let base := 8*((D:ℝ)/(H-D))+4*D*Q^2+(Q*(W:ℝ)*C+u*c*W)^2/h+2*d*c*W
  let target := (K:ℝ)*base+xs/h+2*Q*ys+τ*(bs+bl)
  let out := trueVisibleFIFOReadout G T W (rankBin J B)
  let cost := extraLatchedRawCost out ok (trueRankPoissonCost G T r J B W p u c C h)
  let old := fun tr=>∑ i∈range K,actualCursorOldSquare G univ (truePathCursor G T K tr i)
  let live := fun tr=>Q*(∑ i∈range K,actualCursorActiveClip G univ (truePathCursor G T K tr i))
  let badW := fun tr=>∃ i≤K,W<(active (truePathCursor G T K tr i).state.queue).length
  let smooth := fun (tr : Path (Arrival (V:=V)) K)=>
    (∀ i : Fin K,ok (readHistory out (pathReadAt K [] tr i).1) ∧
      trueRankPoissonReadGuard G T r J B W p h (pathReadAt K [] tr i).1 ∧
      H≤((truePathCursor G T K tr i.val).state.unseen.card:ℝ) ∧
      cursorQ (truePathCursor G T K tr i.val)≤Q ∧
      |cursorQ (truePathCursor G T K tr i.val)-u|≤d ∧
      (active (truePathCursor G T K tr i.val).state.queue).length≤W) ∧
    (∑ i : Fin K,visibleRowMeanSquare G r p (truePathCursor G T K tr i.val))-5*old tr≤xs ∧
    (∑ i : Fin K,visibleRowSlotError G J B c (truePathCursor G T K tr i.val))≤ys
  change probability Law (fun tr=>target<rawCostSum cost (finalHistory K [] tr))≤_
  have hH : (D:ℝ)<H := by
    have h := (Nat.cast_le (α:=ℝ)).mpr hGap
    push_cast at h
    dsimp only [H,N]
    linarith
  have hGap' : K*(D+1)<Fintype.card V := by
    rw [Nat.add_mul,one_mul] at hGap
    omega
  have hQ : 0≤Q := div_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg D).trans hH.le)
  have hτ : 0≤τ := (by norm_num : (0:ℝ)≤4).trans (le_max_right _ _)
  have hIn (tr : Path (Arrival (V:=V)) K) (hFail : target<rawCostSum cost (finalHistory K [] tr)) :
      ¬smooth tr ∨ bs+bl<old tr+live tr := by
    classical
    by_contra! hn
    obtain ⟨⟨Hstep,hX,hY⟩,hRare⟩ := hn
    have hB := actual_true_visible_path_bill_sum G T r J B W K p u c C h D H Q d hB hu hc hC hh
      (Nat.cast_nonneg _) hH hd tr ok (fun i=>(Hstep i).1) (fun i=>(Hstep i).2.1)
      (fun x=>Nat.cast_le.mpr (hDeg x)) (fun i=>(Hstep i).2.2.1)
      (fun i=>(Hstep i).2.2.2.1) (fun i=>(Hstep i).2.2.2.2.1) (fun i=>(Hstep i).2.2.2.2.2)
    dsimp only at hB
    rw [Fin.sum_univ_eq_sum_range (fun i=>actualCursorActiveClip G univ (truePathCursor G T K tr i))] at hB
    have ho : 0≤old tr := by
      apply sum_nonneg
      intro i _
      unfold actualCursorOldSquare
      split <;> positivity
    have hl : 0≤live tr := by
      apply mul_nonneg hQ
      apply sum_nonneg
      intro i _
      unfold actualCursorActiveClip
      split <;> positivity
    have hO : (5/h)*old tr≤τ*old tr := mul_le_mul_of_nonneg_right (le_max_left _ _) ho
    have hL : 4*live tr≤τ*live tr := mul_le_mul_of_nonneg_right (le_max_right _ _) hl
    have hXL := div_le_div_of_nonneg_right hX hh.le
    have he : (5*old tr)/h=(5/h)*old tr := by ring
    rw [sub_div,he] at hXL
    have hYL := mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num : (0:ℝ)≤2) hQ)
    have hTL := mul_le_mul_of_nonneg_left hRare hτ
    rw [mul_add] at hTL
    rw [mul_assoc 4 Q] at hB
    change rawCostSum cost (finalHistory K [] tr)≤(K:ℝ)*base+
      (∑ i : Fin K,visibleRowMeanSquare G r p (truePathCursor G T K tr i.val))/h+
      2*Q*(∑ i : Fin K,visibleRowSlotError G J B c (truePathCursor G T K tr i.val))+
      4*(live tr) at hB
    change (K:ℝ)*base+xs/h+2*Q*ys+τ*(bs+bl)<rawCostSum cost (finalHistory K [] tr) at hFail
    linarith only [hFail,hB,hO,hL,hXL,hYL,hTL]
  have hUnion := (probability_mono Law _ _ hIn).trans
    (probability_union_le Law (fun tr=>¬smooth tr) (fun tr=>bs+bl<old tr+live tr))
  have hTail := actual_canonical_joint_clipping_tail G r hr K W D M hK hKr hGap' x0 C bs bl hC hbs hbl hCode hDeg
  exact hUnion.trans ((add_le_add_right hTail _).trans_eq (by ring))

#print axioms true_cost_tail_from_smooth_inputs
end
end JSP960.CriticalQuery.Predictable

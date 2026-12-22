module

public import CriticalQueryActualLateSurplusPhysicalBill
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

theorem actual_late_surplus_row_multi_bill
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (D : ℝ) (hD : 8≤D)
    (h : List (IntegerAction W×OrderedArrival W V)) (x : V)
    (hRoom : D/4≤((hostHits G x (orderedFineCursor G T W h).state.unseen).card:ℝ))
    (m : ℕ) (hm : m≤(hostHits G x (orderedFineCursor G T W h).state.unseen).card)
    (E : Finset (Fin m×I)) (Y : I→V) (hDiff : ∀ z : ↥E,x≠Y z.val.2) :
    let S := orderedFineCursor G T W h
    let B := hostHits G x S.state.unseen
    let P := trueUniformOrderedDraw m B hm
    let F := actualRetainedRowMark G Y m E
    markMultiWeight (mapLaw P F)≤∑ e∈(univ : Finset ↥E).offDiag,
          if e.1.val.1=e.2.val.1 then
            (4/D)*(tripleCodegree G x (Y e.1.val.2) (Y e.2.val.2):ℝ)
          else 32*(Wh.B:ℝ)^2/D^2 := by
  classical
  let S := orderedFineCursor G T W h
  let B := hostHits G x S.state.unseen
  let M : ℝ := B.card
  have hPos : 0<D := by linarith
  have hm0 : 2≤M := by change D/4≤M at hRoom; linarith
  have hmP : 0<M := by linarith
  have hFrac : 1/M≤4/D := by
    rw [div_le_div_iff₀ hmP hPos]
    change D/4≤M at hRoom
    linarith
  have hAt (z : ↥E) : ((B∩neighbors G (Y z.val.2)).card:ℝ)≤(Wh.B:ℝ) := by
    have hSub : B⊆neighbors G x := filter_subset_filter _ (subset_univ _)
    have hC := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (inter_subset_inter hSub (Subset.rfl :
      neighbors G (Y z.val.2)⊆neighbors G (Y z.val.2))))
    have hBd := Wh.codegrees x (Y z.val.2) (hDiff z)
    have hEq : (neighbors G x∩neighbors G (Y z.val.2)).card=(hostHits G x (neighbors G (Y z.val.2))).card := by
      congr 1
      ext q
      simp [hostHits,neighbors,and_comm]
    rw [hEq] at hC
    rw [codegreeOff,ite_eq_right (hDiff z)] at hBd
    exact hC.trans hBd
  dsimp only
  apply (mark_multi_debt_ordered_pairs (trueUniformOrderedDraw m B hm) (actualRetainedRowMark G Y m E)).trans
  apply sum_le_sum
  intro e _
  apply (actual_retained_row_mark_pair_charge G Y m B hm E e).trans
  by_cases hs : e.1.val.1=e.2.val.1
  · rw [actualRetainedRowPairDebt,ite_eq_left hs,ite_eq_left hs]
    have hSub : B∩(neighbors G (Y e.1.val.2)∩neighbors G (Y e.2.val.2))⊆
        (neighbors G x∩neighbors G (Y e.1.val.2))∩neighbors G (Y e.2.val.2) := by
      have hC : B⊆neighbors G x := filter_subset_filter _ (subset_univ _)
      rw [inter_assoc]
      exact inter_subset_inter hC Subset.rfl
    have hC := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hSub)
    change ((B∩(neighbors G (Y e.1.val.2)∩neighbors G (Y e.2.val.2))).card:ℝ) / M≤_
    apply (div_le_div_of_nonneg_right hC hmP.le).trans
    rw [div_eq_inv_mul,←one_div]
    exact mul_le_mul_of_nonneg_right hFrac (Nat.cast_nonneg _)
  · rw [actualRetainedRowPairDebt,ite_eq_right hs,ite_eq_right hs]
    have hmNat : 1≤B.card := by
      have hh : 1≤(B.card:ℝ) := by change 2≤(B.card:ℝ) at hm0; linarith
      exact_mod_cast hh
    rw [Nat.cast_mul,Nat.cast_sub hmNat,Nat.cast_one]
    change ((B∩neighbors G (Y e.1.val.2)).card:ℝ)*((B∩neighbors G (Y e.2.val.2)).card:ℝ)/
      (M*(M-1))≤ _
    have hPos' : 0<M-1 := by linarith
    have hInvDen : 1/(M*(M-1))≤32/D^2 := by
      rw [div_le_div_iff₀ (mul_pos hmP hPos') (sq_pos_of_pos hPos)]
      have hS : (D/4)^2≤M^2 := pow_le_pow_left₀ (by positivity) hRoom _
      nlinarith only [hS,mul_nonneg hmP.le (show 0≤M-2 by linarith)]
    have hDC := mul_le_mul (hAt e.1) (hAt e.2) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc
      _ ≤ (1/(M*(M-1)))*(Wh.B:ℝ)^2 := by
        rw [show (Wh.B:ℝ)^2=(Wh.B:ℝ)*(Wh.B:ℝ) by ring,one_div,
          ←div_eq_inv_mul]
        exact div_le_div_of_nonneg_right hDC (mul_pos hmP hPos').le
      _ ≤ _ := (mul_le_mul_of_nonneg_right hInvDen (sq_nonneg _)).trans_eq (by ring)


#print axioms actual_late_surplus_row_multi_bill
end
end JSP960.CriticalQuery.FixedSample


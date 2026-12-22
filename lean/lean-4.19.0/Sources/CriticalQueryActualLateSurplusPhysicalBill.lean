module

public import CriticalQueryActualLateRetainedSurplusRow
public import CriticalQueryActualLateRetainedFreshRate
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

theorem actual_late_exact_surplus_row_tv_bill
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (D : ℝ) (hD : 8≤D)
    (h : List (IntegerAction W×OrderedArrival W V)) (x : V) (xs : List V)
    (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (hGen : 2≤(orderedFineCursor G T W h).state.queue.generation)
    (hInv : literalLatePhysicalInvariant G Wh T W d h)
    (hRoot : literalRootSafety G (orderedFineCursor G T W h).state)
    (hK : h.length≤Wh.K)
    (hRoom : D/4≤((hostHits G x (orderedFineCursor G T W h).state.unseen).card:ℝ))
    (m : ℕ) (hm : m≤(hostHits G x (orderedFineCursor G T W h).state.unseen).card)
    (E : Finset (Fin m×I)) (Y : I→V)
    (hDiff : ∀ z : ↥E,x≠Y z.val.2)
    (hMass : ((E.card:ℝ)*(Wh.B:ℝ))/D≤1) :
    let S := orderedFineCursor G T W h
    let B := hostHits G x S.state.unseen
    let P := trueUniformOrderedDraw m B hm
    let M := actualRetainedRowMark G Y m E
    let w := fun z : ↥E=>codegreeOff G x (Y z.val.2)/D
    ∃ raw : FiniteLaw (Option ↥E),
      (∀ z : ↥E,raw.mass (some z)=w z) ∧
      halfMassL1 (mapLaw P M) (mapLaw raw singletonMark)≤
        (∑ z : ↥E, ((4/D)*(∑ q∈S.state.processed,(tripleCodegree G x (Y z.val.2) q:ℝ))+
          (4*(Wh.B:ℝ)/D^2)*(|degreeReal G x-D|+((Wh.K*Wh.B+Wh.K:ℕ):ℝ))))+
        (3/2)*∑ e∈(univ : Finset ↥E).offDiag,
          if e.1.val.1=e.2.val.1 then
            (4/D)*(tripleCodegree G x (Y e.1.val.2) (Y e.2.val.2):ℝ)
          else 32*(Wh.B:ℝ)^2/D^2 := by
  classical
  let S := orderedFineCursor G T W h
  let B := hostHits G x S.state.unseen
  let M : ℝ := B.card
  let w := fun z : ↥E=>codegreeOff G x (Y z.val.2)/D
  have hPos : 0<D := by linarith
  have hm0 : 2≤M := by change D/4≤M at hRoom; linarith
  have hmP : 0<M := by linarith
  have hw (z : ↥E) : 0≤w z := by
    dsimp [w]
    apply div_nonneg _ hPos.le
    unfold codegreeOff
    split <;> positivity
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
  have hTot : (∑ z,w z)≤1 := by
    calc
      _ ≤ ∑ _z : ↥E,(Wh.B:ℝ)/D := sum_le_sum (fun z _=>div_le_div_of_nonneg_right (Wh.codegrees x _ (hDiff z)) hPos.le)
      _ = ((E.card:ℝ)*(Wh.B:ℝ))/D := by
        rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
        ring
      _ ≤ _ := hMass
  refine ⟨categoricalHazard w hw hTot,fun _=>rfl,?_⟩
  apply (actual_retained_row_surplus_mismatch G Y m B hm E w hw hTot).trans
  apply add_le_add
  · apply sum_le_sum
    intro z _
    exact actual_late_retained_fresh_rate_debt G Wh T W d D hPos h x (Y z.val.2) xs hNow hGen
      (hDiff z) hInv hRoot hK hRoom
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum
    intro e _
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

#print axioms actual_late_exact_surplus_row_tv_bill
end
end JSP960.CriticalQuery.FixedSample

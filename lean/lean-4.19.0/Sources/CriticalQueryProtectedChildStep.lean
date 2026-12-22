module

public import CriticalQueryRawMarkPairs
@[expose] public section

/-! Exact one-step private-walk replacement with physical host neighbors.
The ordinary walk uses the whole row; the designated rank sees its fresh
row minus earlier siblings. The overlap loss is the exact missing fraction. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem uniformRootLaw_nested_halfMassL1 (F U : Finset V)
    (hF : F.Nonempty) (hU : U.Nonempty) (hFU : F⊆U) :
    halfMassL1 (uniformRootLaw F hF) (uniformRootLaw U hU)=1-(F.card:ℝ)/U.card := by
  rw [←overlap_debt_eq_halfMassL1,overlapDebt]
  have he (x : V) : overlapAtom (uniformRootLaw F hF) (uniformRootLaw U hU) x =
      if x∈F then 1/(U.card:ℝ) else 0 := by
    unfold overlapAtom
    by_cases h : x∈F
    · simp only [uniformRootLaw,ite_eq_left h,ite_eq_left (hFU h)]
      exact min_eq_right (one_div_le_one_div_of_le (Nat.cast_pos.mpr (card_pos.mpr hF)) (Nat.cast_le.mpr (card_le_card hFU)))
    · simp only [uniformRootLaw,ite_eq_right h]
      exact min_eq_left ((uniformRootLaw U hU).nonneg x)
  simp_rw [he]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  ring

theorem protected_child_step_after_earlier_siblings (F U H : Finset V) (hFU : F⊆U)
    (h : (F\H).Nonempty) (hU : U.Nonempty) (D L b : ℝ) (hD : 0<D)
    (hU0 : D≤(U.card:ℝ)) (hLoss : (U.card:ℝ)-(F.card:ℝ)≤L)
    (hSiblings : (H.card:ℝ)≤b) :
    halfMassL1 (uniformRootLaw (F\H) h) (uniformRootLaw U hU)≤(L+b)/D := by
  rw [uniformRootLaw_nested_halfMassL1 (F\H) U h hU (sdiff_subset.trans hFU)]
  have hU' : 0<(U.card:ℝ) := hD.trans_le hU0
  have he : (F.card:ℝ)-((F\H).card:ℝ) ≤ (H.card:ℝ) := by
    have hNat : (F\H).card=F.card-(F∩H).card := by
      rw [←card_sdiff_of_subset (show F∩H⊆F from inter_subset_left)]
      congr 1
      ext x
      simp [mem_sdiff]
    rw [hNat,Nat.cast_sub (card_le_card inter_subset_left),sub_sub_cancel]
    exact Nat.cast_le.mpr (card_le_card inter_subset_right)
  have hLost : (U.card:ℝ)-((F\H).card:ℝ)≤L+b := by linarith only [he,hSiblings,hLoss]
  have hLost0 : 0≤L+b := by
    have hh := (Nat.cast_le (α:=ℝ)).mpr (card_le_card (show F\H⊆U from sdiff_subset.trans hFU))
    linarith only [hh,hLost]

  calc
    1-(((F\H).card:ℝ)/U.card)=((U.card:ℝ)-((F\H).card:ℝ))/(U.card:ℝ) := by
      rw [sub_div,div_self hU'.ne']
    _≤(L+b)/(U.card:ℝ) := div_le_div_of_nonneg_right hLost hU'.le
    _≤(L+b)/D := div_le_div_of_nonneg_left hLost0 hD hU0

#print axioms protected_child_step_after_earlier_siblings
end
end JSP960.CriticalQuery.Predictable

module

public import ZigzagTwoSeedSmall
public import ZigzagTwoSeedNearSum
@[expose] public section

/-! The conditional third-tag sum for two actual seeds under a bounded
signed field, uniformly in the forced pairs and retained labels. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

variable {n b : ℕ}

theorem tiltedThird_nonneg (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) (s t u : Label n b) : 0 ≤ tiltedThird R θ z s t u := by
  unfold tiltedThird taggedMarginal tiltedAbsence fieldNormaliser
  positivity [nn u]

theorem tiltedThird_swap (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ) (s t u : Label n b) :
    tiltedThird R θ z s t u = tiltedThird R θ z t s u := by
  unfold tiltedThird
  rw [union_comm (inside s.val) (inside t.val)]

private theorem outside_add_overlap (s t u : Label n b) :
    (seedOutside s t u).card + ((s.val ∪ t.val) ∩ u.val).card = b := by
  rw [inter_comm]
  exact (card_sdiff_add_card_inter _ _).trans (mem_powersetCard.mp u.property).2

theorem tiltedThird_le_small (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {zmax η : ℝ} (zbound : ∀ s, z s ≤ zmax) (hη : 0 ≤ η)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) {s t u : Label n b} (hu : retained R u) :
    tiltedThird R θ z s t u ≤ (2*exp (η*b.choose 2)*zmax)*
      (2:ℝ)^(((s.val ∪ t.val) ∩ u.val).card.choose 2)/(2:ℝ)^(b.choose 2) := by
  let d := ((s.val ∪ t.val) ∩ u.val).card.choose 2
  let C := 2*exp (η*b.choose 2)*zmax
  have znn := (nn u).trans (zbound u)
  have orient (s t : Label n b) (h : (seedRight s t u).card ≤ (seedLeft s t u).card) :
      tiltedThird R θ z s t u ≤ C/(2:ℝ)^(b.choose 2-((s.val ∪ t.val) ∩ u.val).card.choose 2) := by
    have a := tiltedThird_le_near R θ z nn zbound hη field hu h
    have card : b-(seedOutside s t u).card = ((s.val ∪ t.val) ∩ u.val).card := by
      have h := outside_add_overlap s t u
      omega
    rw [card] at a
    refine a.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..)
  have h : tiltedThird R θ z s t u ≤ C/(2:ℝ)^(b.choose 2-d) := by
    rcases le_total (seedRight s t u).card (seedLeft s t u).card with h|h
    · exact orient s t h
    · rw [tiltedThird_swap R θ z s t u]
      have hh := orient t s h
      rwa [union_comm t.val s.val] at hh
  refine h.trans_eq ?_
  have le : d ≤ b.choose 2 := Nat.choose_mono 2 ((card_le_card inter_subset_right).trans_eq (mem_powersetCard.mp u.property).2)
  change C/(2:ℝ)^(b.choose 2-d) = C*(2:ℝ)^d/(2:ℝ)^(b.choose 2)
  conv_rhs => rw [← Nat.sub_add_cancel le,pow_add]
  field_simp

theorem twoSeedSmall_sum (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {zmax η : ℝ} (zbound : ∀ s, z s ≤ zmax) (hη : 0 ≤ η)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) (s t : Label n b) (hn : b ≤ n)
    (hs : smallSeedRatio n b ≤ 1) (hm : middleSeedRatio n b ≤ 1) :
    (∑ u ∈ (univ : Finset (Label n b)).filter (fun u => retained R u ∧
      2 ≤ ((s.val ∪ t.val) ∩ u.val).card ∧ 5*((s.val ∪ t.val) ∩ u.val).card ≤ 4*b),
        tiltedThird R θ z s t u) ≤ 2*exp (η*b.choose 2)*zmax*expected n b*twoSeedSmallBudget n b := by
  let V := s.val ∪ t.val
  let j (u : Label n b) := (V∩u.val).card
  let A := (univ : Finset (Label n b)).filter fun u => retained R u ∧ 2 ≤ j u ∧ 5*j u ≤ 4*b
  let J := (range (b+1)).filter (fun j => 2 ≤ j ∧ 5*j ≤ 4*b)
  let C := (2*exp (η*b.choose 2)*zmax)/(2:ℝ)^(b.choose 2)
  have znn := (nn s).trans (zbound s)
  have Cnn : 0 ≤ C := by unfold C; positivity
  have size : V.card ≤ 2*b := (card_union_le _ _).trans_eq (by rw [(mem_powersetCard.mp s.property).2,
    (mem_powersetCard.mp t.property).2,two_mul])
  have fibre := sum_fiberwise_of_maps_to (s:=A) (t:=J) (g:=j) (fun u hu => by
    obtain ⟨_,_,h⟩ := mem_filter.mp hu
    have c := (card_le_card (inter_subset_right : V∩u.val ⊆ u.val)).trans_eq (mem_powersetCard.mp u.property).2
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold j; omega),h⟩) (tiltedThird R θ z s t)
  change (∑ u ∈ A, tiltedThird R θ z s t u) ≤ _
  rw [← fibre]
  refine (sum_le_sum (g:=fun j => C*(((blockSlice V b j).card:ℝ)*(2:ℝ)^(j.choose 2))) fun d hd => ?_).trans ?_
  · have sub : A.filter (fun u => j u = d) ⊆ blockSlice V b d := fun u hu =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
    refine (sum_le_sum (g:=fun _ => C*(2:ℝ)^(d.choose 2)) fun u hu => ?_).trans ?_
    · have h := tiltedThird_le_small R θ z nn zbound hη field (s:=s) (t:=t) (u:=u)
        (mem_filter.mp (mem_filter.mp hu).1).2.1
      change tiltedThird R θ z s t u ≤ (2*exp (η*b.choose 2)*zmax)*(2:ℝ)^((j u).choose 2)/(2:ℝ)^(b.choose 2) at h
      rw [(mem_filter.mp hu).2] at h
      exact h.trans_eq (by unfold C; ring)
    · rw [sum_const,nsmul_eq_mul,← mul_assoc]
      convert mul_le_mul_of_nonneg_right (show (_:ℝ) ≤ (blockSlice V b d).card from Nat.cast_le.mpr (card_le_card sub))
        (show 0 ≤ C*(2:ℝ)^(d.choose 2) by positivity) using 1 <;> ring
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (smallSeed_normalised_sum size hn hs hm) Cnn).trans_eq ?_
    unfold C expected
    ring

def nearThirdSet (R : ER.Edges n) (s t : Label n b) : Finset (Label n b) :=
  univ.filter (fun u => retained R u ∧ 5*(seedOutside s t u).card ≤ b ∧
    (seedRight s t u).card ≤ (seedLeft s t u).card)

theorem twoSeedNear_sum (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {zmax η : ℝ} (zbound : ∀ s, z s ≤ zmax) (hη : 0 ≤ η)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) (s t : Label n b) (hb : 0 < b)
    (small : nearSeedRatio n b ≤ 1/2) :
    ∑ u ∈ nearThirdSet R s t, tiltedThird R θ z s t u ≤ 4*exp (η*b.choose 2)*zmax*exclusiveBudget b := by
  let A := nearThirdSet R s t
  let r (u : Label n b) := (seedOutside s t u).card
  let l (u : Label n b) := (seedRight s t u).card
  let Ridx := (range (b+1)).filter (fun r => 5*r ≤ b)
  let Lidx := range (b+1)
  let f := tiltedThird R θ z s t
  have hr (u : Label n b) : r u ≤ b := (card_le_card sdiff_subset).trans_eq (mem_powersetCard.mp u.property).2
  have hl (u : Label n b) : l u ≤ b := (card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp u.property).2
  have hf := sum_fiberwise_of_maps_to (s:=A) (t:=Ridx) (g:=r) (fun u hu => by
    have h := (mem_filter.mp hu).2.2.1
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hr u)),h⟩) f
  change (∑ u ∈ A, f u) ≤ _
  rw [← hf]
  refine (sum_le_sum (g:=fun j => ∑ m ∈ Lidx,
      ∑ u ∈ (nearSeedSlice s t j m).filter (fun u => retained R u ∧
        (seedRight s t u).card ≤ (seedLeft s t u).card), f u) fun j hj => ?_).trans ?_
  · have hl' := sum_fiberwise_of_maps_to (s:=A.filter (fun u => r u = j)) (t:=Lidx) (g:=l)
      (fun u _ => mem_range.mpr (Nat.lt_succ_of_le (hl u))) f
    rw [← hl']
    refine sum_le_sum fun m _ => sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => tiltedThird_nonneg R θ z nn s t u)
    intro u hu
    obtain ⟨h,hm⟩ := mem_filter.mp hu
    obtain ⟨h,hj⟩ := mem_filter.mp h
    obtain ⟨_,hret,_,ord⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj,hm⟩,hret,ord⟩
  · exact nearSeedSlice_sum R θ z nn zbound hη field s t hb small

def thirdNeighbors (R : ER.Edges n) (s t : Label n b) : Finset (Label n b) :=
  univ.filter (fun u => retained R u ∧ 2 ≤ ((s.val ∪ t.val) ∩ u.val).card)

theorem twoSeedExtension_sum (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {zmax η : ℝ} (zbound : ∀ s, z s ≤ zmax) (hη : 0 ≤ η)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) (s t : Label n b) (hb : 0 < b) (hn : b ≤ n)
    (hsmall : smallSeedRatio n b ≤ 1) (hm : middleSeedRatio n b ≤ 1) (hnear : nearSeedRatio n b ≤ 1/2) :
    (∑ u ∈ thirdNeighbors R s t, tiltedThird R θ z s t u) ≤
      2*exp (η*b.choose 2)*zmax*expected n b*twoSeedSmallBudget n b +
      8*exp (η*b.choose 2)*zmax*exclusiveBudget b := by
  let A := (univ : Finset (Label n b)).filter fun u => retained R u ∧
    2 ≤ ((s.val∪t.val)∩u.val).card ∧ 5*((s.val∪t.val)∩u.val).card ≤ 4*b
  let B := nearThirdSet R s t
  let C := nearThirdSet R t s
  let f := tiltedThird R θ z s t
  have sub : thirdNeighbors R s t ⊆ A ∪ B ∪ C := by
    intro u hu
    obtain ⟨_,ret,adj⟩ := mem_filter.mp hu
    by_cases small : 5*((s.val∪t.val)∩u.val).card ≤ 4*b
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ret,adj,small⟩))
    · have h := outside_add_overlap s t u
      have near : 5*(seedOutside s t u).card ≤ b := by omega
      rcases le_total (seedRight s t u).card (seedLeft s t u).card with left|right
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ret,near,left⟩))
      · have swapped : (seedOutside t s u).card = (seedOutside s t u).card := by unfold seedOutside; rw [union_comm]
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ret,swapped.symm ▸ near,right⟩)
  have union_le (X Y : Finset (Label n b)) : ∑ u ∈ X ∪ Y, f u ≤ (∑ u ∈ X, f u)+(∑ u ∈ Y, f u) := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun u _ => tiltedThird_nonneg R θ z nn s t u)
  have c : ∑ u ∈ C, f u ≤ 4*exp (η*b.choose 2)*zmax*exclusiveBudget b := by
    simpa only [C,f,tiltedThird_swap R θ z t s] using twoSeedNear_sum R θ z nn zbound hη field t s hb hnear
  refine (sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => tiltedThird_nonneg R θ z nn s t u)).trans
    ((union_le (A ∪ B) C).trans ((add_le_add (union_le A B) le_rfl).trans ?_))
  have l := twoSeedSmall_sum R θ z nn zbound hη field s t hn hsmall hm
  have m := twoSeedNear_sum R θ z nn zbound hη field s t hb hnear
  exact (add_le_add (add_le_add l m) c).trans_eq (by ring)

end Response.Zigzag.Replica.FibreRepair

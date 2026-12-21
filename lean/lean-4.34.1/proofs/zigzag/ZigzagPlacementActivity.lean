module

public import ZigzagPlacementMoment
@[expose] public section

/-! Sum the placement activities by group size. The resulting terms
depend only on the number of residual vertices, the candidate size,
and the maximum class size. -/
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots

variable {n b k : ℕ} {V : Block n} {P : Finset (Block n)}

def placementTerm (x j c i : ℕ) : ℝ :=
  (j.choose i:ℝ) * x * ((c-1).descFactorial (i-1):ℝ) * 2^(i.choose 2) *
    (1 / ((x-j:ℕ):ℝ))^i

private theorem supported_in_label {V U S : Block n}
    (h : S ∈ (supports (inside U) V).erase ∅) : S ⊆ U ∧ 2 ≤ S.card := by
  have root := (mem_filter.mp (mem_erase.mp h).2).2
  have subset : S ⊆ U := by
    rw [← root]
    have inc : marked (inside U) S ⊆ marked (inside U) U := by
      rw [marked, marked, inter_self]
      exact inter_subset_right
    exact (union_subset_union (image_subset_image inc) (image_subset_image inc)).trans
      (point_subset (inside U) U)
  refine ⟨subset, ?_⟩
  by_contra! hsmall
  have empty : inside S = ∅ := by
    apply card_eq_zero.mp
    rw [inside_size]
    exact Nat.choose_eq_zero_of_lt hsmall
  have he : S = ∅ := by
    simpa [marked, empty, points] using root.symm
  exact (mem_erase.mp h).1 he

private theorem group_le_size (V U D : Block n) :
    groupActivity V U D ≤ ∑ i ∈ Icc 2 U.card,
      (U.card.choose i:ℝ) * (D.card.descFactorial i:ℝ) * 2^(i.choose 2) *
        (1 / ((V.card - U.card : ℕ):ℝ))^i := by
  let E := U.powerset.filter fun S => 2 ≤ S.card
  let a (i : ℕ) : ℝ := (D.card.descFactorial i:ℝ) * 2^(i.choose 2) *
    (1 / ((V.card-U.card:ℕ):ℝ))^i
  have incl : (supports (inside U) V).erase ∅ ⊆ E := by
    intro S h
    obtain ⟨sub, card⟩ := supported_in_label h
    exact mem_filter.mpr ⟨mem_powerset.mpr sub,card⟩
  calc
    _ ≤ ∑ S ∈ (supports (inside U) V).erase ∅, a S.card := by
      apply sum_le_sum
      intro S h
      have count : (marked (inside U) S).card ≤ S.card.choose 2 := by
        rw [← inside_size S]
        exact card_le_card inter_subset_left
      have act : activity (inside U) 2 S ≤ (2:ℝ)^(S.card.choose 2) := by
        rw [activity, ite_eq_right (mem_erase.mp h).1]
        exact (sub_le_self _ (by norm_num)).trans (pow_le_pow_right₀ (by norm_num) count)
      unfold a
      exact mul_le_mul_of_nonneg_right
        (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right act (by positivity :
          0 ≤ (D.card.descFactorial S.card:ℝ))) (by positivity)
    _ ≤ ∑ S ∈ E, a S.card :=
      sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by unfold a; positivity)
    _ = _ := by
      have within (S : Block n) (h : S ∈ E) : S.card ∈ Icc 2 U.card :=
        mem_Icc.mpr ⟨(mem_filter.mp h).2,card_le_card (mem_powerset.mp (mem_filter.mp h).1)⟩
      rw [← sum_fiberwise_of_maps_to within]
      refine sum_congr rfl fun i hi => ?_
      have e : E.filter (fun S => S.card = i) = U.powersetCard i := by
        ext S
        simp only [E, mem_filter, mem_powerset, mem_powersetCard]
        constructor
        · rintro ⟨⟨hs,_⟩,rfl⟩
          exact ⟨hs,rfl⟩
        · rintro ⟨hs,rfl⟩
          exact ⟨⟨hs,(mem_Icc.mp hi).1⟩,rfl⟩
      rw [sum_congr rfl (fun S h => congrArg a (mem_filter.mp h).2), e, sum_const,
        nsmul_eq_mul, card_powersetCard]
      unfold a
      ring

private theorem desc_sum_le (hp : P ∈ parts V b k) {c i : ℕ}
    (hcap : ∀ D ∈ P, D.card ≤ c) (hi : 0 < i) :
    (∑ D : P, D.val.card.descFactorial i) ≤ V.card * (c-1).descFactorial (i-1) := by
  obtain ⟨i,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have total : (∑ D : P, D.val.card) = V.card := by
    obtain ⟨_,_,union,disj⟩ := mem_filter.mp hp
    change (∑ D ∈ P.attach, D.val.card) = V.card
    rw [sum_attach P (fun D => D.card), ← card_biUnion (fun D hD F hF ne => disj D hD F hF ne)]
    exact congrArg Finset.card union
  have row (D : P) : D.val.card.descFactorial (i+1) ≤ D.val.card * (c-1).descFactorial i := by
    cases hD : D.val.card with
    | zero =>
      rw [Nat.zero_descFactorial_succ, Nat.zero_mul]
    | succ r =>
      rw [Nat.succ_descFactorial_succ]
      apply Nat.mul_le_mul_left
      rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
      have hr : r ≤ c-1 := by have := hcap D.val D.property; omega
      exact Finset.prod_le_prod fun j _ => Nat.sub_le_sub_right hr j
  exact (sum_le_sum (s:=univ) (fun D _ => row D)).trans_eq (by rw [← sum_mul, total])

theorem placementActivity_le_terms (U : Block n) (hp : P ∈ parts V b k) {c : ℕ}
    (hcap : ∀ D ∈ P, D.card ≤ c) :
    placementActivity V U P ≤ ∑ i ∈ Icc 2 (min U.card c),
      placementTerm V.card U.card c i := by
  refine (sum_le_sum (s:=univ) (fun D _ => group_le_size V U D.val)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (g:=fun i => placementTerm V.card U.card c i) fun i hi => ?_).trans_eq ?_
  · have h := desc_sum_le hp hcap (show 0 < i from lt_of_lt_of_le (by norm_num) (mem_Icc.mp hi).1)
    have eq : (∑ D : P, (U.card.choose i:ℝ) * (D.val.card.descFactorial i:ℝ) * 2^(i.choose 2) *
        (1 / ((V.card-U.card:ℕ):ℝ))^i) =
        (U.card.choose i:ℝ) * (∑ D : P, (D.val.card.descFactorial i:ℝ)) * 2^(i.choose 2) *
          (1 / ((V.card-U.card:ℕ):ℝ))^i := by rw [mul_sum, sum_mul, sum_mul]
    rw [eq, placementTerm, mul_assoc (U.card.choose i:ℝ) (V.card:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)) (by positivity)) (by positivity)
  · symm
    refine sum_subset ?_ ?_
    · exact Icc_subset_Icc_right (min_le_left _ _)
    · intro i hi h
      have two := (mem_Icc.mp hi).1
      have lt : c < i := by
        have h₁ := (mem_Icc.mp hi).2
        by_contra! le
        exact h (mem_Icc.mpr ⟨two, le_min h₁ le⟩)
      have off : (c-1).descFactorial (i-1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [placementTerm, off]

end Response.Zigzag.Replica.FibreRepair

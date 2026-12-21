module

public import ZigzagTwoSeedGeometry
public import Response.Zigzag.Slice
@[expose] public section

/-! The small and intermediate intersection ranges for a third label
meeting two seed labels. Counting against their union only suffices in
this range. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

variable {n b : ℕ}

def blockSlice (V : Block n) (b j : ℕ) : Finset (Label n b) :=
  univ.filter (fun t => (V ∩ t.val).card = j)

theorem blockSlice_card_le (V : Block n) (b j : ℕ) :
    (blockSlice V b j).card ≤ V.card.choose j * (n-V.card).choose (b-j) := by
  let T := V.powersetCard j ×ˢ (Vᶜ : Block n).powersetCard (b-j)
  have card : T.card = V.card.choose j * (n-V.card).choose (b-j) := by
    simp only [T,card_product,card_powersetCard,card_compl,Fintype.card_fin]
  rw [← card]
  apply card_le_card_of_injOn (fun (t : Label n b) => (V ∩ t.val,t.val \ V))
  · intro t h
    have hj := (mem_filter.mp h).2
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,hj⟩,
      mem_powersetCard.mpr ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,?_⟩⟩
    have c := card_sdiff_add_card_inter t.val V
    rw [inter_comm,hj,(mem_powersetCard.mp t.property).2] at c
    change (t.val \ V).card = b-j
    omega
  · intro t ht u hu eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨left,right⟩ := eq
    exact Subtype.ext (by
      calc
        t.val = (t.val \ V) ∪ (V ∩ t.val) := by rw [inter_comm,sdiff_union_inter]
        _ = (u.val \ V) ∪ (V ∩ u.val) := by rw [left,right]
        _ = u.val := by rw [inter_comm,sdiff_union_inter])

theorem blockSlice_far (V : Block n) (b : ℕ) {j : ℕ} (hj : j ≤ b) (hV : V.card ≤ 2*b) :
    (blockSlice V b j).card * (n+1-b)^j ≤ n.choose b * (2*b^2)^j := by
  by_cases large : V.card < j
  · have empty : blockSlice V b j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      have h := (mem_filter.mp ht).2
      have c := card_le_card (inter_subset_left : V ∩ t.val ⊆ V)
      omega
    rw [empty,card_empty,zero_mul]
    exact Nat.zero_le _
  have hVj : j ≤ V.card := by omega
  have hx : (n-j).choose (b-j) * (n+1-b)^j ≤ n.choose b * b^j := by
    refine (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : n+1-b ≤ n+1-j) j).trans
      (n.pow_sub_le_descFactorial j))).trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_left _ (b.descFactorial_le_pow j))
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
    have he := Nat.choose_mul (n:=n) hj
    apply le_of_eq
    calc
      _ = j.factorial * (n.choose j * (n-j).choose (b-j)) := by ring
      _ = _ := by rw [← he]; ring
  have c1 : V.card.choose j ≤ (2*b)^j := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hV _)
  have c2 := Nat.choose_mono (b-j) (Nat.sub_le_sub_left hVj n)
  refine (Nat.mul_le_mul_right _ ((blockSlice_card_le V b j).trans (Nat.mul_le_mul c1 c2))).trans ?_
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ hx).trans_eq (by rw [mul_left_comm,← mul_pow];ring)

def smallSeedRatio (n b : ℕ) : ℝ := 2*(b:ℝ)^2/((n+1-b:ℕ):ℝ)

def middleSeedRatio (n b : ℕ) : ℝ := smallSeedRatio n b * (2:ℝ)^((2/5:ℝ)*b)

def twoSeedSmallBudget (n b : ℕ) : ℝ :=
  (b+1:ℝ)*(2^45*(smallSeedRatio n b)^2+(middleSeedRatio n b)^11)

theorem twoSeedSmallBudget_nonneg (n b : ℕ) : 0 ≤ twoSeedSmallBudget n b := by
  unfold twoSeedSmallBudget
  refine mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) ?_)
  apply pow_nonneg
  unfold middleSeedRatio smallSeedRatio
  exact mul_nonneg (by positivity) (rpow_pos_of_pos (by norm_num) _).le

theorem smallSeed_normalised_sum {V : Block n} (hV : V.card ≤ 2*b) (hn : b ≤ n)
    (hs : smallSeedRatio n b ≤ 1) (hm : middleSeedRatio n b ≤ 1) :
    (∑ j ∈ (range (b+1)).filter (fun j => 2 ≤ j ∧ 5*j ≤ 4*b),
      ((blockSlice V b j).card:ℝ)*(2:ℝ)^(j.choose 2)) ≤
      (n.choose b:ℝ)*twoSeedSmallBudget n b := by
  have den : 0 < ((n+1-b:ℕ):ℝ) := by exact_mod_cast (show 0 < n+1-b by omega)
  have bounds (j : ℕ) (hj : j ≤ b) : ((blockSlice V b j).card:ℝ) ≤
      (n.choose b:ℝ)*(smallSeedRatio n b)^j := by
    unfold smallSeedRatio
    rw [div_pow,← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast blockSlice_far V b hj hV
  have sub (j : ℕ) (hj : j ∈ (range (b+1)).filter (fun j => 2 ≤ j ∧ 5*j ≤ 4*b)) :
      ((blockSlice V b j).card:ℝ)*(2:ℝ)^(j.choose 2) ≤
        (n.choose b:ℝ)*(2^45*(smallSeedRatio n b)^2+(middleSeedRatio n b)^11) := by
    obtain ⟨hj,hmin,hmax⟩ := mem_filter.mp hj
    have hj' : j ≤ b := by have h := mem_range.mp hj; omega
    refine (mul_le_mul_of_nonneg_right (bounds j hj') (by positivity)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases small : j ≤ 10
    · refine (mul_le_mul (pow_le_pow_of_le_one (by unfold smallSeedRatio; positivity) hs hmin)
        (pow_le_pow_right₀ (by norm_num) ((Nat.choose_mono 2 small).trans (by decide : (10:ℕ).choose 2 ≤ 45)))
        (by positivity) (by unfold smallSeedRatio; positivity)).trans ?_
      rw [mul_comm]
      exact le_add_of_nonneg_right (by unfold middleSeedRatio smallSeedRatio; positivity)
    · have hlog : (j.choose 2:ℝ) ≤ (j:ℝ)*((2/5:ℝ)*b) := by
        have hcast : 5*(j:ℝ) ≤ 4*b := by exact_mod_cast hmax
        rw [Nat.cast_choose_two]
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (show 0 ≤ (4:ℝ)*b-5*j by linarith),
          Nat.cast_nonneg (α:=ℝ) j]
      have pow_ : (2:ℝ)^(j.choose 2) ≤ ((2:ℝ)^((2/5:ℝ)*b))^j := by
        rw [← Real.rpow_natCast,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm ((2/5:ℝ)*b)]
        exact rpow_le_rpow_of_exponent_le (by norm_num) hlog
      refine (mul_le_mul_of_nonneg_left pow_ (by unfold smallSeedRatio; positivity)).trans ?_
      rw [← mul_pow,← middleSeedRatio]
      exact (pow_le_pow_of_le_one (by unfold middleSeedRatio smallSeedRatio; positivity) hm
        (by omega : 11 ≤ j)).trans (le_add_of_nonneg_left (by unfold smallSeedRatio; positivity))
  refine (sum_le_sum sub).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have count : ((range (b+1)).filter (fun j => 2 ≤ j ∧ 5*j ≤ 4*b)).card ≤ b+1 :=
    (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  refine (mul_le_mul_of_nonneg_right (show (_:ℝ) ≤ ((b+1:ℕ):ℝ) from Nat.cast_le.mpr count)
    (by unfold middleSeedRatio smallSeedRatio; positivity)).trans_eq ?_
  unfold twoSeedSmallBudget
  push_cast
  ring

end Response.Zigzag.Replica.FibreRepair

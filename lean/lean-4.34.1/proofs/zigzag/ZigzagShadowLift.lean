module

public import ZigzagExclTypical
@[expose] public section

/-! Extending a smaller class in every possible way bounds its exposure
to forced holes by the existing dirty mass at the larger size. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Shadow
open Residue
variable {n b : ℕ} {Y : Finset (Label n (b+1))} {t : Label n b} {s : Label n (b+1)}

def above (t : Label n b) :=
  univ.filter (fun s : Label n (b+1) => t.val ⊆ s.val)

def below (s : Label n (b+1)) :=
  univ.filter (fun t : Label n b => t.val ⊆ s.val)

theorem above_count (t : Label n b) : (above t).card = n-b := by
  have hs : (above t).image Subtype.val =
      (powersetCard (b+1) (univ : Block n)).filter (fun J => t.val ⊆ J) := by
    ext D
    constructor
    · intro h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨s.property,(mem_filter.mp hs).2⟩
    intro h
    obtain ⟨hd,ht⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨⟨D,hd⟩,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective,hs,Cover.extend,
    (mem_powersetCard.mp t.property).2,ite_eq_left (Nat.le_succ b),mul_one,
    Nat.add_sub_cancel_left,Nat.choose_one_right]

theorem below_count (s : Label n (b+1)) : (below s).card ≤ b+1 := by
  have hs : (below s).image Subtype.val ⊆ powersetCard b s.val := by
    intro D h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨(mem_filter.mp ht).2,(mem_powersetCard.mp t.property).2⟩
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card hs).trans ?_
  rw [card_powersetCard,(mem_powersetCard.mp s.property).2,Nat.choose_succ_self_right]

def touched (Y : Finset (Label n (b+1))) (t : Label n b) :=
  ¬Disjoint (inside t.val) (Zigzag.holes Y)

def cost (Y : Finset (Label n (b+1))) (t : Label n b) :=
  if touched Y t then 1/(2:ℝ)^(inside t.val \ Zigzag.holes Y).card else 0

theorem lift (hs : s ∈ above t \ Y) : cost Y t ≤ 2^b * Hazard.dirty Y s := by
  obtain ⟨h,hY⟩ := mem_sdiff.mp hs
  have hi := smaller (mem_filter.mp h).2
  unfold cost
  split
  · rename_i hbad
    have hd : ¬Disjoint (inside s.val) (Zigzag.holes Y) := fun hp => hbad (hp.mono_left hi)
    rw [Hazard.dirty,ite_eq_right (not_or.mpr ⟨hY,hd⟩),Hazard.prob,Hazard.free,
      ← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have he : inside s.val \ Zigzag.holes Y ⊆
        (inside s.val \ inside t.val) ∪ (inside t.val \ Zigzag.holes Y) := by
      intro e he
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
      by_cases hh : e ∈ inside t.val
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hh,h₂⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨h₁,hh⟩)
    refine (card_le_card he).trans ((card_union_le _ _).trans ?_)
    rw [card_sdiff_of_subset hi,inside_size,inside_size,(mem_powersetCard.mp s.property).2,
      (mem_powersetCard.mp t.property).2,Nat.choose_succ_succ' b 1,Nat.choose_one_right,show 1+1=(2:ℕ) by rfl]
    omega
  exact mul_nonneg (by positivity) (Hazard.dirty_nn _ _)

theorem row (Y : Finset (Label n (b+1))) (t : Label n b) :
    ((n-b-Y.card:ℕ):ℝ) * cost Y t ≤ ∑ s ∈ above t, 2^b * Hazard.dirty Y s := by
  have hn : 0 ≤ cost Y t := by unfold cost;split <;> positivity
  have hh : n-b-Y.card ≤ (above t \ Y).card := by
    rw [← above_count t]
    exact le_card_sdiff _ _
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) hn).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum fun _ h => lift h).trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => mul_nonneg (by positivity) (Hazard.dirty_nn _ _))

theorem charge (Y : Finset (Label n (b+1))) :
    ((n-b-Y.card:ℕ):ℝ) * (∑ t, cost Y t) ≤ (b+1:ℝ)*2^b*Hazard.dirt Y := by
  rw [mul_sum]
  refine (sum_le_sum (s:=univ) (fun t _ => row Y t)).trans ?_
  simp only [above,sum_filter]
  rw [sum_comm,Hazard.dirt,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast below_count s)
    (mul_nonneg (by positivity) (Hazard.dirty_nn _ _))

#print axioms charge
end Response.Zigzag.Replica.Shadow

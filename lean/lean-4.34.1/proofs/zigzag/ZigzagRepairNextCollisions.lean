module

public import ZigzagRepairNextSlice
public import ZigzagRepairNextPacking
@[expose] public section

/-! Expected number of forbidden b-set pairs and the corresponding
exceptional event. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

variable {j : ℕ} {G : Graph n}

def band (b : ℕ) := (range b).filter fun j => 3 ≤ j ∧ j+2 ≤ b

def hit (G : Graph n) (b j : ℕ) :=
  ∑ s : Label n b, ∑ t ∈ slice s j, Zigzag.miss (inside s.val) G * Zigzag.miss (inside t.val) G

theorem hit_nn (G : Graph n) (b j : ℕ) : 0 ≤ hit G b j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (miss_nn _ _) (miss_nn _ _)

theorem hit_positive {s t : Label n b}
    (hs : Disjoint G.val (inside s.val)) (ht : Disjoint G.val (inside t.val))
    (h₂ : t ∈ slice s j) : 1 ≤ hit G b j := by
  unfold hit
  have e : 1 ≤ Zigzag.miss (inside s.val) G * Zigzag.miss (inside t.val) G := by
    rw [Zigzag.miss,Zigzag.miss,ite_eq_left hs,ite_eq_left ht,mul_one]
  have u := single_le_sum (f:=fun z : Label n b =>
    Zigzag.miss (inside s.val) G * Zigzag.miss (inside z.val) G)
    (fun _ _ => mul_nonneg (miss_nn _ _) (miss_nn _ _)) h₂
  have v := single_le_sum (f:=fun i : Label n b =>
    ∑ z ∈ slice i j, Zigzag.miss (inside i.val) G * Zigzag.miss (inside z.val) G)
    (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (miss_nn _ _) (miss_nn _ _)) (mem_univ s)
  exact e.trans (u.trans v)

theorem not_isolated (h : ¬Isolated G b) : 1 ≤ ∑ j ∈ band b, hit G b j := by
  by_contra! bad
  apply h
  intro s hs t ht l
  by_contra! u
  have h₁ : (s.val ∩ t.val).card ∈ band b :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_of_succ_lt u),l,u⟩
  have h₂ : t ∈ slice s (s.val ∩ t.val).card := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have a : Disjoint G.val (inside s.val) := (mem_filter.mp hs).2
  have e : Disjoint G.val (inside t.val) := (mem_filter.mp ht).2
  exact bad.not_ge ((hit_positive a e h₂).trans
    (single_le_sum (f:=hit G b) (fun _ _ => hit_nn _ _ _) h₁))

theorem hit_bound (a : j ∈ band b) (hn : b ≤ n)
    (hr : Sharp.ratio n b ≤ 1) (hc : Sharp.tail n b ≤ 1) (hd : rim n b ≤ 1) :
    (∑ G : Graph n, hit G b j) ≤ Fintype.card (Graph n) * (expected n b * middlePrice n b) := by
  let D := (2:ℝ)^(b.choose 2)
  have he (i : Label n b) :
      D^2 * (∑ t ∈ slice i j, ∑ G : Graph n, Zigzag.miss (inside i.val) G * Zigzag.miss (inside t.val) G) ≤
      Fintype.card (Graph n) * (middlePrice n b * D) := by
    rw [mul_sum]
    simp_rw [show D = (2:ℝ)^(b.choose 2) from rfl,joint]
    have hu (t) (ht : t ∈ slice i j) : (i.val ∩ t.val).card = j := (mem_filter.mp ht).2
    simp_rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    obtain ⟨lo,hi⟩ := (mem_filter.mp a).2
    refine le_trans ?_ (slice_price i lo hi hn hr hc hd)
    rw [←nsmul_eq_mul,←sum_const]
    exact le_of_eq (sum_congr rfl fun t ht => by rw [hu t ht])
  have e := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [←mul_sum,sum_const,card_univ,nsmul_eq_mul,size] at e
  unfold hit
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=slice _ j)]
  apply le_of_mul_le_mul_left _ (show 0 < D^2 by unfold D; positivity)
  refine e.trans_eq ?_
  unfold D expected
  field_simp

def collisions (n b : ℕ) := (univ : Finset (Graph n)).filter fun G => ¬Isolated G b

theorem collisions_bound (hn : b ≤ n)
    (hr : Sharp.ratio n b ≤ 1) (hc : Sharp.tail n b ≤ 1) (hd : rim n b ≤ 1) :
    fraction (collisions n b) ≤ b * (expected n b * middlePrice n b) := by
  have h : ((collisions n b).card:ℝ) ≤ ∑ G : Graph n, ∑ j ∈ band b, hit G b j := by
    calc
      _ = ∑ _ ∈ collisions n b, (1:ℝ) := by simp
      _ ≤ ∑ G ∈ collisions n b, ∑ j ∈ band b, hit G b j :=
        sum_le_sum fun _ e => not_isolated (mem_filter.mp e).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sum_nonneg fun _ _ => hit_nn _ _ _)
  rw [sum_comm] at h
  unfold fraction
  apply (div_le_iff₀ (by positivity)).mpr
  refine h.trans ((sum_le_sum (fun _ e => hit_bound e hn hr hc hd)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_assoc (b:ℝ),mul_comm _ (Fintype.card (Graph n):ℝ)]
  have p := middle_nonneg n b
  unfold expected
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range _))) (by positivity)

#print axioms collisions_bound
end Distance

end Response.Zigzag.Replica.FibreRepair

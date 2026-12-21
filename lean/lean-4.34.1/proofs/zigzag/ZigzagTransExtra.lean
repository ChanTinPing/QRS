module

public import ZigzagTransCredit
@[expose] public section

/-! On the complementary side only a single placement is involved.
Its nongeneric, nonstar mass controls both impossible placements
and the remaining lower-bound error. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard
variable {c : ℕ} {U : Finset (Block n)} {D : Block n} {x : Fin n}
  {s l : Label n (c+1)}

variable {Z : Finset (Label n (c+1))}

def extra (Z : Finset (Label n (c+1))) (U : Finset (Block n)) (F : ER.Edges n) :=
  activeList Z F \ (generic Z F ∪ stars U (F ∪ Zigzag.holes Z) c)

def extraCost (Z : Finset (Label n (c+1))) (U : Finset (Block n)) (F : ER.Edges n) :=
  ∑ i ∈ extra Z U F, singlePay (F ∪ Zigzag.holes Z) i

theorem extra_nn (Z : Finset (Label n (c+1))) (U : Finset (Block n)) (F : ER.Edges n) :
    0 ≤ extraCost Z U F := sum_nonneg fun _ _ => (pay_pos _ _).le

theorem nonempty (h : Pack U F c) (he : extraCost Z U F < 1)
    (hs : s ∈ activeList Z F) : (req (F ∪ Zigzag.holes Z) s).Nonempty := by
  by_cases a : s ∈ generic Z F
  · have hh := double Z F s a
    have hc := Nat.choose_mono 2 (show 4 ≤ c+1 by have := h.large; omega)
    have hp : (2:ℝ)^6 ≤ (2:ℝ)^((c+1).choose 2) := pow_le_pow_right₀ (by norm_num) hc
    by_contra! hh'
    rw [hh',card_empty,pow_zero,div_one,fair,← mul_div_assoc,eq_div_iff (by positivity)] at hh
    linarith
  by_cases b : s ∈ stars U (F ∪ Zigzag.holes Z) c
  · rw [← card_pos,req_size h subset_union_left b]
    have := h.large
    omega
  have e : s ∈ extra Z U F := mem_sdiff.mpr ⟨hs,fun v => (mem_union.mp v).elim a b⟩
  have low : singlePay (F ∪ Zigzag.holes Z) s ≤ extraCost Z U F :=
    single_le_sum (f := singlePay (F ∪ Zigzag.holes Z)) (fun i _ => (pay_pos _ i).le) e
  by_contra! hh
  rw [singlePay,hh,card_empty,pow_zero,div_one] at low
  exact he.not_ge low

def forcedPay (Z : Finset (Label n (c+1))) (U : Finset (Block n)) (F : ER.Edges n) :=
  (2 + 8*fair (c+1))*Hazard.budget Z F +
    (stars U (F ∪ Zigzag.holes Z) c).card*((1/(2:ℝ)^c)+2*(1/(2:ℝ)^c)^2) +
    2*extraCost Z U F

theorem forced_sum (h : Pack U F c) (he : extraCost Z U F < 1) :
    ∑ i ∈ activeList Z F, quadraticPay (F ∪ Zigzag.holes Z) i ≤ forcedPay Z U F := by
  let E := F ∪ Zigzag.holes Z
  let S := stars U E c
  have sub : activeList Z F ⊆ (generic Z F ∪ S) ∪ extra Z U F := by
    intro i hi
    by_cases h : i ∈ generic Z F ∪ S
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩)
  have dis : Disjoint (generic Z F) S := (stars_disjoint h).symm.mono_left subset_union_left
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
    add_nonneg (pay_pos _ _).le (by positivity))) ?_
  rw [sum_union (show Disjoint (generic Z F ∪ S) (extra Z U F) from disjoint_sdiff_self_right),
    sum_union dis,forcedPay,budget_eq,extraCost,mul_sum,mul_sum]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine sum_le_sum fun i hi => ?_
    have hh : singlePay E i = 2*fair (c+1) := double Z F i hi
    change quadraticPay E i ≤ _
    rw [quadraticPay,hh]
    exact le_of_eq (by ring)
  · rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i hi => ?_
    change quadraticPay E i ≤ _
    rw [quadraticPay,singlePay,req_size h subset_union_left hi]
  exact sum_le_sum fun i hi => pay_small (nonempty h he (mem_sdiff.mp hi).1)

theorem forced_lower (h : Pack U F c) (he : extraCost Z U F < 1)
    {t : EdgeField n} {r : ℝ} (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r) :
    base Z F t * exp (-forcedPay Z U F) ≤ avoid Z F t :=
  avoidance_lower nn lim Subset.rfl (fun _ => nonempty h he) (forced_sum h he)
#print axioms forced_lower

end Response.Zigzag.Replica.FibreRepair.Transition
end

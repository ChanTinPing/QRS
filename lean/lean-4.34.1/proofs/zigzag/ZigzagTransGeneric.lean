module

public import ZigzagTransLayers
@[expose] public section

/-! The exponent earned by the first, generic list, for either
unforced (z=1) or forced (z=2) free pairs. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard

def multiplier (Y : Finset (Label n b)) (F E : ER.Edges n) (z : ℝ) :=
  ∀ s ∈ generic Y F, 1/(2:ℝ)^(req (E ∪ Zigzag.holes Y) s).card = z * fair b

theorem simple (Y : Finset (Label n b)) (F : ER.Edges n) :
    multiplier Y F ∅ 1 := by
  intro s hs
  rw [empty_union,req,sdiff_eq_self_of_disjoint (mem_filter.mp hs).2.1,
    inside_size,(mem_powersetCard.mp s.property).2,one_mul,fair]

theorem double (Y : Finset (Label n b)) (F : ER.Edges n) :
    multiplier Y F F 2 := by
  intro s hs
  obtain ⟨_,hd,he⟩ := mem_filter.mp hs
  have h : (req (F ∪ Zigzag.holes Y) s).card + 1 = b.choose 2 := by
    rw [show req (F ∪ Zigzag.holes Y) s = (inside s.val \ Zigzag.holes Y) \ F by
      ext; simp [req,not_or,and_assoc,and_comm],sdiff_eq_self_of_disjoint hd,← he,
      card_sdiff_add_card_inter,inside_size,(mem_powersetCard.mp s.property).2]
  rw [fair,← h,pow_succ]
  field_simp

def rowsCost (Y : Finset (Label n b)) (F : ER.Edges n) := ∑ s ∈ generic Y F, row Y s

theorem rowCost_nn (Y : Finset (Label n b)) (F : ER.Edges n) : 0 ≤ rowsCost Y F :=
  sum_nonneg fun _ _ => row_nn _ _

theorem budget_eq (Y : Finset (Label n b)) (F : ER.Edges n) :
    Hazard.budget Y F = ∑ _s ∈ generic Y F, fair b := by
  rw [sum_const,nsmul_eq_mul,fair,mul_one_div,Hazard.budget]

def savingFloor (Y : Finset (Label n b)) (F : ER.Edges n) (r z : ℝ) :=
  (1-(b.choose 2:ℝ)*r)*z*Hazard.budget Y F - 4*rowsCost Y F

theorem saving_lower {r z : ℝ} {t : EdgeField n} (hr : 0 ≤ r)
    (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r)
    (hf : E ⊆ F) (hz : multiplier Y F E z) :
    savingFloor Y F r z ≤
    saving (ER.pairs n) (odds t) (req (E ∪ Zigzag.holes Y)) (firstList Y F) (generic Y F) := by
  rw [savingFloor,budget_eq,rowsCost,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  refine sub_le_sub ?_ (active_damage nn lim hi hf)
  let A := req (E ∪ Zigzag.holes Y) i
  have sub : A ⊆ inside i.val := sdiff_subset
  have hc : (A.card:ℝ) ≤ b.choose 2 := by
    have := card_le_card sub
    rw [inside_size,(mem_powersetCard.mp i.property).2] at this
    exact_mod_cast this
  rw [mul_assoc _ z,← hz i hi,← mul_div_assoc,mul_one]
  exact (div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hc hr) _) (by positivity)).trans
    (monomial nn lim (sub.trans (inside_subset _))).1

theorem reduced_bound {r z : ℝ} {t : EdgeField n} (hr : 0 ≤ r)
    (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r)
    (hf : E ⊆ F) (hz : multiplier Y F E z) :
    reduced Y F E t ≤ base Y F t * exp (-savingFloor Y F r z) :=
  (reduced_le _ _ hf).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (saving_lower hr nn lim hf hz)))
    (surv_nn (o := odds t) (fun _ => (exp_pos _).le) _ _ _))
#print axioms reduced_bound

end Response.Zigzag.Replica.FibreRepair.Transition
end

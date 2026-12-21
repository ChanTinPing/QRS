module

public import ZigzagTransMonomials
@[expose] public section

/-! The overlap errors for clean candidates can be aggregated
before the edge interpolation. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard

def row (Y : Finset (Label n b)) (s : Label n b) :=
  ∑ l ∈ Hazard.near s, (fair b + dirty Y l) * plain s l

theorem row_nn (Y : Finset (Label n b)) (s : Label n b) : 0 ≤ row Y s :=
  sum_nonneg fun l _ => mul_nonneg (add_nonneg (fair_pos _).le (dirty_nn _ _))
    (by unfold plain; positivity)

theorem rows (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (Y J : Finset (Label n b)) :
    ∑ s ∈ J, row Y s ≤ (J.card*fair b + dirt Y)*Cover.subtotal n b 2 0 := by
  unfold row
  simp only [add_mul,sum_add_distrib]
  refine add_le_add ?_ (reverse_sum g he Y J)
  simp only [← mul_sum]
  rw [mul_sum,mul_assoc,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (plain_sum g he s) (fair_pos _).le

theorem prob_upper {s : Label n b} (hs : s ∈ pending Y) :
    Hazard.prob Y s ≤ fair b + dirty Y s := by
  by_cases hd : Disjoint (inside s.val) (Zigzag.holes Y)
  · rw [Hazard.prob,Hazard.free,sdiff_eq_self_of_disjoint hd,inside_size,(mem_powersetCard.mp s.property).2]
    exact le_add_of_nonneg_right (dirty_nn _ _)
  rw [dirty,ite_eq_right (not_or.mpr ⟨(mem_sdiff.mp hs).2,hd⟩)]
  exact le_add_of_nonneg_left (fair_pos _).le

theorem row_bound {t : EdgeField n} {r : ℝ} (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r)
    {s : Label n b} (hd : Disjoint (inside s.val) (Zigzag.holes Y)) :
    damage (ER.pairs n) (odds t) (req (Zigzag.holes Y)) (pending Y) s ≤ row Y s := by
  unfold damage row
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (fun _ h => link_near h) (fun l _ _ => mul_nonneg
      (add_nonneg (fair_pos _).le (dirty_nn _ _)) (by unfold plain; positivity)))
  intro l hl
  have h := pair_upper nn lim (Zigzag.holes Y) s l
  rw [show req (Zigzag.holes Y) s = inside s.val from sdiff_eq_self_of_disjoint hd,
    inside_size,(mem_powersetCard.mp s.property).2] at h
  exact h.trans (mul_le_mul_of_nonneg_right (prob_upper (mem_links.mp hl).1)
    (by positivity))
#print axioms row_bound

end Response.Zigzag.Replica.FibreRepair.Transition
end

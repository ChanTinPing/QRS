module

public import ZigzagTransGeneric
@[expose] public section

/-! On the denominator side, charge each clean activated label to
one of its forced pairs. Dirty labels enter only through their
activated mass, which can be controlled in placement mean. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard

def singlePay (E : ER.Edges n) (s : Label n b) :=
  1/(2:ℝ)^(req E s).card

def quadraticPay (E : ER.Edges n) (s : Label n b) :=
  singlePay E s + 2*(singlePay E s)^2

theorem pay_pos (E : ER.Edges n) (s : Label n b) : 0 < singlePay E s := by
  unfold singlePay
  positivity

theorem pay_half {s : Label n b} (h : (req E s).Nonempty) : singlePay E s ≤ 1/2 := by
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  exact le_self_pow₀ (by norm_num) (card_pos.mpr h).ne'

theorem pay_small {s : Label n b} (h : (req E s).Nonempty) :
    quadraticPay E s ≤ 2*singlePay E s := by
  unfold quadraticPay
  nlinarith only [mul_le_mul_of_nonneg_left (pay_half h) (pay_pos E s).le]

theorem avoidance_lower {t : EdgeField n} {r z : ℝ} (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r)
    (hf : E ⊆ F)
    (nonempty : ∀ i ∈ activeList Y F, (req (E ∪ Zigzag.holes Y) i).Nonempty)
    (pay : ∑ i ∈ activeList Y F, quadraticPay (E ∪ Zigzag.holes Y) i ≤ z) :
    base Y F t * exp (-z) ≤ avoid Y E t := by
  have p (i : Label n b) : cubeMarginal (ER.pairs n) (odds t) (req (E ∪ Zigzag.holes Y)) i ≤
      singlePay (E ∪ Zigzag.holes Y) i :=
    (monomial nn lim (show req (E ∪ Zigzag.holes Y) i ⊆ ER.pairs n from
      sdiff_subset.trans (inside_subset _))).2
  refine le_trans ?_ (base_lower Y t hf (fun _ h => (p _).trans (pay_half (nonempty _ h))))
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (le_trans ?_ pay)))
    (surv_nn (o := odds t) (fun _ => (exp_pos _).le) _ _ _)
  apply sum_le_sum
  intro i _
  exact add_le_add (p i) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (oddsProbability_nonneg _ _ (fun _ => (exp_pos _).le) _) (p i) 2) (by norm_num))

def activatedDirt (Y : Finset (Label n b)) (F : ER.Edges n) :=
  ∑ s ∈ activeList Y F, dirty Y s

def noForcePay (Y : Finset (Label n b)) (F : ER.Edges n) :=
  (1+2*fair b) * (F.card * Uniform.intensity n b) + 2*activatedDirt Y F

theorem denominator {G : Graph n} (hb : 2 ≤ b) (hn : b ≤ n) (hf : F ⊆ ER.pairs n) :
    ∑ i ∈ activeList (seen G b) F, quadraticPay (Zigzag.holes (seen G b)) i ≤
      noForcePay (seen G b) F := by
  let Y := seen G b
  let H := Zigzag.holes Y
  rw [noForcePay,activatedDirt,← total_count hb hn hf,sum_div,mul_sum,mul_sum]
  have hp (s : Label n b) : 0 ≤ (1+2*fair b)*(countPair s F/(2:ℝ)^(b.choose 2)) := by
    have := fair_pos b
    unfold countPair
    positivity
  refine le_trans ?_ (add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ (activeList Y F))
    (fun s _ _ => hp s)) le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  obtain ⟨hy,h⟩ := mem_filter.mp hs
  by_cases hd : Disjoint (inside s.val) H
  · have hi : 1 ≤ countPair s F := by
      unfold countPair
      exact_mod_cast card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
    have he : singlePay H s = fair b := by
      rw [singlePay,req,sdiff_eq_self_of_disjoint hd,inside_size,(mem_powersetCard.mp s.property).2,fair]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num) (dirty_nn _ _)))
    change quadraticPay H s ≤ _
    rw [quadraticPay,he,show fair b + 2*(fair b)^2 = (1+2*fair b)*fair b by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hi (by positivity))
      (by have := fair_pos b; positivity)
  refine le_trans ?_ (le_add_of_nonneg_left (hp _))
  change quadraticPay H s ≤ 2*dirty Y s
  rw [dirty,ite_eq_right (not_or.mpr ⟨(mem_sdiff.mp hy).2,hd⟩)]
  exact pay_small (observed_nz G b s hy)
#print axioms denominator

end Response.Zigzag.Replica.FibreRepair.Transition
end

module

public import Response.Zigzag.Laplace
@[expose] public section

/-! Conditional Laplace estimate with a counted loss for non-neutral labels.
The neutral-label calculation adapts the earlier DotHighDebit draft. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica.Laplace
open Residue
variable {n a b : ℕ} {Y : Finset (Label n a)} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n} {E : ER.Edges n} {r : ℝ}

def liftCost (n b : ℕ) := ((b:ℝ)+1) * (2*Cover.premium b * Cover.bill n b 2 0 0)

def over (u : Label n a) (b : ℕ) :=
  univ.filter (fun t : Label n b => 2 ≤ (t.val ∩ u.val).card)

def pay (u : Label n a) (t : Label n b) :=
  (2:ℝ)^((t.val ∩ u.val).card.choose 2) / 2^(b.choose 2)

theorem lift_sum (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (u : Label n (b+1)) : ∑ t ∈ over u b, pay u t ≤ liftCost n b := by
  let R := u.val.powerset.filter fun T => 2 ≤ T.card ∧ T.card+0 ≤ b
  have hh (t) (ht : t ∈ over u b) : (t.val ∩ u.val) ∈ R := by
    refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,(mem_filter.mp ht).2,?_⟩
    exact (card_le_card inter_subset_left).trans (mem_powersetCard.mp t.property).2.le
  have hx := Cover.truncated g (le_refl 0) (by norm_num) (by norm_num : (0:ℝ) ≤ 3)
    (Cover.prem_nn b) he (mem_powersetCard.mp u.property).2.le 0 2
  refine le_trans ?_ hx
  rw [← sum_fiberwise_of_maps_to hh]
  apply sum_le_sum
  intro T _
  let U := (over u b).filter fun t => t.val ∩ u.val = T
  have hu : U.image Subtype.val ⊆ Cover.labels (Cover.menu n b) T := by
    intro V hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_union_left _ t.property,(mem_filter.mp ht).2 ▸ inter_subset_left⟩
  rw [Cover.intensityCost,Cover.intensity,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ =>
    mul_nonneg (by unfold Cover.activity; positivity) (Cover.p_nn _ _)))
  rw [sum_image Subtype.val_injective.injOn]
  apply sum_le_sum
  intro t ht
  have hp : 1 ≤ Cover.premium b := by
    unfold Cover.premium Cover.allowance
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  simp only [pay,(mem_filter.mp ht).2,Cover.activity,Cover.fee,ite_self,zero_mul,exp_zero,one_mul,
    Cover.pay,(mem_powersetCard.mp t.property).2]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hp) (by positivity)

theorem reverse_sum (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (Y : Finset (Label n (b+1))) (J : Finset (Label n b)) :
    (∑ s ∈ J, ∑ u ∈ across Y s, cost Y s u / 2^(b.choose 2)) ≤
      (expected n (b+1) + Hazard.dirt Y)*liftCost n b := by
  let f (s : Label n b) (u : Label n (b+1)) :=
    if u ∈ across Y s then cost Y s u / 2^(b.choose 2) else 0
  let L (u : Label n (b+1)) := 1/(2:ℝ)^((b+1).choose 2) + Hazard.dirty Y u
  have hh (s) : ∑ u ∈ across Y s, cost Y s u / 2^(b.choose 2) = ∑ u, f s u := by
    unfold f
    rw [← sum_filter]
    congr 1
    ext t
    simp only [mem_filter,mem_univ,true_and]
  have hL : expected n (b+1) + Hazard.dirt Y = ∑ u, L u := by
    unfold L
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,size,mul_one_div]
    rfl
  simp_rw [hh]
  rw [sum_comm,hL,sum_mul]
  apply sum_le_sum
  intro u _
  let D := J.filter (fun s => u ∈ across Y s)
  have hx : ∑ s ∈ J, f s u ≤ L u * ∑ s ∈ D, pay u s := by
    unfold f D
    rw [← sum_filter,mul_sum]
    apply sum_le_sum
    intro s hs
    have hu := (mem_filter.mp (mem_filter.mp hs).2).2.1
    have hp : Hazard.prob Y u ≤ L u := by
      unfold L Hazard.dirty
      split
      · rename_i h
        rw [Hazard.prob,Hazard.free,sdiff_eq_self_of_disjoint (h.resolve_left hu),inside_size,
          (mem_powersetCard.mp u.property).2,add_zero]
      exact le_add_of_nonneg_left (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right hp (by unfold pay; positivity))
    unfold cost Hazard.prob pay
    exact le_of_eq (by ring)
  refine hx.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (lift_sum g he u))
    (add_nonneg (by positivity) (Hazard.dirty_nn _ _)))
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ hs => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hs).2).2.2⟩)
    (fun _ _ _ => by unfold pay; positivity)



theorem neutral_missing (Y : Finset (Label n a)) (E : ER.Edges n) (hb : 2 ≤ b) (hn : b ≤ n) (he : E ⊆ ER.pairs n) :
    expected n b - (neutral Y E b).card / (2:ℝ)^(b.choose 2) ≤
      ((Zigzag.holes Y ∪ E).card : ℝ) * Uniform.intensity n b := by
  let F := Zigzag.holes Y ∪ E
  let R := (univ : Finset (Label n b)) \ neutral Y E b
  have hF : F ⊆ ER.pairs n := union_subset (Zigzag.holes_pairs Y) he
  have hR (s : Label n b) (hs : s ∈ R) : 1 ≤ Hazard.countPair s F := by
    have hh : ¬Disjoint (inside s.val) F := by
      rintro hd
      exact (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨mem_univ _,hd⟩)
    obtain ⟨e,he₁,he₂⟩ := not_disjoint_iff.mp hh
    unfold Hazard.countPair
    exact_mod_cast (show 1 ≤ (inside s.val ∩ F).card from card_pos.mpr ⟨e,mem_inter.mpr ⟨he₁,he₂⟩⟩)
  have hcount : (R.card : ℝ) ≤ ∑ s : Label n b, Hazard.countPair s F := by
    rw [← mul_one (R.card:ℝ), ← nsmul_eq_mul, ← sum_const]
    apply (sum_le_sum hR).trans
    exact sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun s _ _ => by
      unfold Hazard.countPair; positivity)
  have hc :=
    card_sdiff_add_card_eq_card (subset_univ (neutral Y E b))
  change R.card + (neutral Y E b).card = _ at hc
  rw [card_univ,Zigzag.size] at hc
  have hcr : ((R.card:ℝ) + (neutral Y E b).card) = n.choose b := by exact_mod_cast hc
  calc
    expected n b - (neutral Y E b).card / (2:ℝ)^(b.choose 2) =
        R.card / (2:ℝ)^(b.choose 2) := by rw [expected,← sub_div,← hcr]; congr 1; ring
    _ ≤ (∑ s : Label n b, Hazard.countPair s F) / (2:ℝ)^(b.choose 2) :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = _ := Hazard.total_count hb hn hF


def toll (Y : Finset (Label n (b+1))) (r : ℝ) :=
  (expected n (b+1) + Hazard.dirt Y)*liftCost n b +
    r * (expected n b * Cover.subtotal n b 2 0)

theorem risk_sum (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (hr : 0 ≤ r) (Y : Finset (Label n (b+1))) (J : Finset (Label n b)) :
    (∑ s ∈ J, risk Y r s) / (2:ℝ)^(b.choose 2) ≤ toll Y r := by
  unfold toll risk
  rw [sum_add_distrib, add_div, ← mul_sum, mul_div_assoc]
  apply add_le_add
  · simpa only [sum_div] using reverse_sum g he Y J
  apply mul_le_mul_of_nonneg_left _ hr
  have h := sum_le_sum_of_subset_of_nonneg (f := fun s : Label n b =>
    ∑ t ∈ Hazard.near s, Hazard.plain s t) (subset_univ J)
    (fun s _ _ => sum_nonneg fun _ _ => by unfold Hazard.plain; positivity)
  apply le_trans (div_le_div_of_nonneg_right
    (h.trans (sum_le_sum fun s _ => Hazard.plain_sum g he s)) (by positivity))
  rw [sum_const,nsmul_eq_mul,card_univ,size,expected,div_mul_eq_mul_div]

theorem debit_sum (g : Cover.Good n b) (he : expected n (b+1) ≤ expected n b)
    (hr : 0 ≤ r) (Y : Finset (Label n (b+1))) (hb : 2 ≤ b) (hn : b ≤ n)
    (hE : E ⊆ ER.pairs n) :
    ∑ s ∈ neutral Y E b, debit Y r s ≤ (1-exp (-r))*
      (toll Y r + ((Zigzag.holes Y ∪ E).card : ℝ)*Uniform.intensity n b - expected n b) := by
  unfold debit
  rw [← sum_div, ← mul_sum, mul_div_assoc, sum_sub_distrib, sum_const,
    nsmul_eq_mul, mul_one, sub_div]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
  linarith only [neutral_missing Y E hb hn hE, risk_sum g he hr Y (neutral Y E b)]
#print axioms debit_sum

end Response.Zigzag.Replica.Laplace
end

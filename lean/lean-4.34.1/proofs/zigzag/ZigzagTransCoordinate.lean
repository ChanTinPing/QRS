module

public import ZigzagTransRows
@[expose] public section
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard

abbrev Pair (n : ℕ) := Fin n × Fin n

def incident (n b : ℕ) (e : Pair n) :=
  univ.filter (fun s : Label n b => e ∈ inside s.val)

def clean (Y : Finset (Label n b)) (e : Pair n) :=
  (incident n b e).filter (fun s => Disjoint (inside s.val) (Zigzag.holes Y))

def fee (Y : Finset (Label n b)) (r : ℝ) (s : Label n b) :=
  row Y s + (b.choose 2:ℝ)*r*fair b +
    if Disjoint (inside s.val) (Zigzag.holes Y) then 0 else fair b

theorem incident_total (v : Label n b → ℝ) :
    ∑ e ∈ ER.pairs n, ∑ s ∈ incident n b e, v s = (b.choose 2:ℝ) * ∑ s, v s := by
  unfold incident
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (inside_subset _),sum_const,nsmul_eq_mul,
    inside_size,(mem_powersetCard.mp s.property).2]

theorem incident_intensity (hb : 2 ≤ b) (hn : b ≤ n) {e : Pair n} (he : e ∈ ER.pairs n) :
    ∑ _s ∈ incident n b e, fair b = Uniform.intensity n b := by
  have h := total_count hb hn (singleton_subset_iff.mpr he)
  rw [card_singleton,Nat.cast_one,one_mul] at h
  have e' (s : Label n b) : countPair s {e} = if e ∈ inside s.val then (1:ℝ) else 0 := by
    by_cases h : e ∈ inside s.val
    · rw [countPair,inter_eq_right.mpr (singleton_subset_iff.mpr h),card_singleton,Nat.cast_one,
        ite_eq_left h]
    rw [countPair,disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr h),
      card_empty,Nat.cast_zero,ite_eq_right h]
  simp_rw [e'] at h
  rw [← sum_filter] at h
  rw [← h,sum_div]
  rfl

theorem clean_subset (Y : Finset (Label n b)) (e : Pair n) :
    clean Y e ⊆ through (req (Zigzag.holes Y)) (pending Y) e := by
  intro s hs
  obtain ⟨hi,hd⟩ := mem_filter.mp hs
  have he := (mem_filter.mp hi).2
  have nh := disjoint_left.mp hd he
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,mem_sdiff.mpr ⟨he,nh⟩⟩
  exact fun hy => nh (mem_biUnion.mpr ⟨s,hy,he⟩)

theorem coordinate_high (hb : 2 ≤ b) (hn : b ≤ n) {t : EdgeField n} {r : ℝ}
    (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r) {e : Pair n} (he : e ∈ ER.pairs n)
    (Y : Finset (Label n b)) :
    (∑ s ∈ through (req (Zigzag.holes Y)) (pending Y) e,
      cubeMarginal (ER.pairs n) (odds t) (req (Zigzag.holes Y)) s) ≤
      Uniform.intensity n b + ∑ s ∈ incident n b e, dirty Y s := by
  rw [← incident_intensity hb hn he,← sum_add_distrib]
  have sub : through (req (Zigzag.holes Y)) (pending Y) e ⊆ incident n b e :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_filter.mp h).2).1⟩
  exact (sum_le_sum (fun _ h => (marginals nn lim (mem_filter.mp h).1).2)).trans
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => add_nonneg (fair_pos _).le (dirty_nn _ _))

theorem coordinate_low (hb : 2 ≤ b) (hn : b ≤ n) {t : EdgeField n} {r : ℝ} (hr : 0 ≤ r)
    (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r) {e : Pair n} (he : e ∈ ER.pairs n)
    (Y : Finset (Label n b)) :
    (∑ s ∈ clean Y e, (damage (ER.pairs n) (odds t) (req (Zigzag.holes Y)) (pending Y) s -
      cubeMarginal (ER.pairs n) (odds t) (req (Zigzag.holes Y)) s)) ≤
      (∑ s ∈ incident n b e, fee Y r s) - Uniform.intensity n b := by
  rw [← incident_intensity hb hn he,← sum_sub_distrib,clean,sum_filter]
  apply sum_le_sum
  intro s hs
  by_cases hd : Disjoint (inside s.val) (Zigzag.holes Y)
  · have h := (marginals nn lim (mem_filter.mp (clean_subset Y e (mem_filter.mpr ⟨hs,hd⟩))).1).1
    rw [nominal,ite_eq_left hd] at h
    rw [ite_eq_left hd,fee,ite_eq_left hd]
    linarith only [h,row_bound nn lim hd]
  rw [ite_eq_right hd,fee,ite_eq_right hd,add_sub_cancel_right]
  exact add_nonneg (row_nn _ _) (mul_nonneg (by positivity) (fair_pos _).le)
#print axioms coordinate_low

end Response.Zigzag.Replica.FibreRepair.Transition
end

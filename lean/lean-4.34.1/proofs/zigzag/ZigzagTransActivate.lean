module

public import ZigzagTransCompare
public import ZigzagTransTilt
@[expose] public section

/-! Activated labels are precisely those whose remaining edge set
shrinks under the forcing. The generic sublist loses one pair, and
the unchanged and generic lists together lose at most one per label. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard

def activeList (Y : Finset (Label n b)) (F : ER.Edges n) :=
  (pending Y).filter fun s => ¬ Disjoint (inside s.val) F

def unchanged (Y : Finset (Label n b)) (F : ER.Edges n) :=
  pending Y \ activeList Y F

def firstList (Y : Finset (Label n b)) (F : ER.Edges n) :=
  generic Y F ∪ unchanged Y F

theorem generic_active : generic Y F ⊆ activeList Y F := by
  intro s hs
  obtain ⟨_,hd,hh⟩ := mem_filter.mp hs
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (inside s.val ∩ F).card by omega)
  obtain ⟨hi,hf⟩ := mem_inter.mp he
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun hy =>
    disjoint_left.mp hd hi (mem_biUnion.mpr ⟨s,hy,hi⟩)⟩,
    fun h => disjoint_left.mp h hi hf⟩

theorem unchanged_disjoint {s : Label n b} (hs : s ∈ unchanged Y F) : Disjoint (inside s.val) F := by
  obtain ⟨hy,h⟩ := mem_sdiff.mp hs
  exact Classical.byContradiction fun hn => h (mem_filter.mpr ⟨hy,hn⟩)

theorem unchanged_req {s : Label n b} (hs : s ∈ unchanged Y F) :
    req (F ∪ Zigzag.holes Y) s = req (Zigzag.holes Y) s := by
  unfold req
  ext e
  constructor
  · exact fun h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun hy =>
      (mem_sdiff.mp h).2 (mem_union_right _ hy)⟩
  intro h
  obtain ⟨hi,hh⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨hi,fun u => (mem_union.mp u).elim
    (disjoint_left.mp (unchanged_disjoint hs) hi) hh⟩

theorem first_sub : firstList Y F ⊆ pending Y := by
  exact union_subset (generic_active.trans (filter_subset _ _)) sdiff_subset

theorem first_loss {s : Label n b} (hs : s ∈ firstList Y F) (hf : E ⊆ F) :
    (req (Zigzag.holes Y) s).card ≤ (req (E ∪ Zigzag.holes Y) s).card + 1 := by
  have h : (req (Zigzag.holes Y) s ∩ E).card ≤ 1 := by
    refine (card_le_card (inter_subset_inter (show req (Zigzag.holes Y) s ⊆ inside s.val
      from sdiff_subset) hf)).trans ?_
    rcases mem_union.mp hs with h|h
    · exact (mem_filter.mp h).2.2.le
    rw [disjoint_iff_inter_eq_empty.mp (unchanged_disjoint h),card_empty]
    omega
  rw [show req (E ∪ Zigzag.holes Y) s = req (Zigzag.holes Y) s \ E by
    ext; simp [req,not_or,and_assoc,and_comm]]
  have := card_sdiff_add_card_inter (req (Zigzag.holes Y) s) E
  omega

theorem shrink {a d : ℕ} (h : a ≤ d+1) :
    1/(2:ℝ)^d ≤ 2*(1/(2:ℝ)^a) := by
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) h

theorem active_damage {t : EdgeField n} {r : ℝ} (nn : ∀ e, 0 ≤ t e) (lim : ∀ e, t e ≤ r)
    {s : Label n b} (hs : s ∈ generic Y F) (hf : E ⊆ F) :
    damage (ER.pairs n) (odds t) (req (E ∪ Zigzag.holes Y)) (firstList Y F) s ≤ 4*row Y s := by
  have hd := (mem_filter.mp hs).2.1
  unfold damage row
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (fun _ h => link_near h) (fun l _ _ => mul_nonneg (by norm_num) (mul_nonneg
      (add_nonneg (fair_pos _).le (dirty_nn _ _)) (by unfold plain; positivity))))
  intro l hl
  have he := (mem_links.mp hl).1
  have h := pair_upper nn lim (E ∪ Zigzag.holes Y) s l
  have ha := (shrink (first_loss he hf)).trans
    (mul_le_mul_of_nonneg_left (prob_upper (first_sub he)) (by norm_num))
  have hb := shrink (first_loss (mem_union_left (unchanged Y F) hs : s ∈ firstList Y F) hf)
  rw [show req (Zigzag.holes Y) s = inside s.val from sdiff_eq_self_of_disjoint hd,
    inside_size,(mem_powersetCard.mp s.property).2] at hb
  refine h.trans ?_
  rw [div_eq_mul_one_div ((2:ℝ)^((s.val ∩ l.val).card.choose 2))]
  refine (mul_le_mul ha (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
    (by have := dirty_nn Y l; have := fair_pos b; positivity)).trans_eq ?_
  unfold plain
  ring
#print axioms active_damage

end Response.Zigzag.Replica.FibreRepair.Transition
end

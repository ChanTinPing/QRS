module

public import Response.Zigzag.Drift
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {n b : ℕ}

theorem clip_back {z h x y : ℝ} (hy : y ∈ Set.Icc z (z+h)) (hxy : x ≤ y) :
    min 1 (y-x) ≤ clip (z-1) (h+1) y - clip (z-1) (h+1) x := by
  obtain ⟨hl,hr⟩ := hy
  unfold clip
  rw [max_eq_left (by linarith : 0 ≤ y-(z-1)),min_eq_right (by linarith : y-(z-1) ≤ h+1+1),
    min_eq_right (max_le (by linarith : x-(z-1) ≤ h+1+1) (by linarith))]
  rw [le_sub_iff_add_le]
  rcases le_total 0 (x-(z-1)) with he|he
  · rw [max_eq_left he]
    linarith [min_le_right (1:ℝ) (y-x)]
  rw [max_eq_right he]
  linarith [min_le_left (1:ℝ) (y-x)]

theorem two_sides (X : Graph n → ℝ) (A : Finset (Graph n)) {z h d : ℝ}
    (hh : 0 ≤ h) (B : Label n b → Graph n → ℝ)
    (hm : ∀ G (i : Label n b), X G ≤ X (plant G i))
    (hb : ∀ i G, 0 ≤ B i G)
    (hzero : ∀ i G, ¬ Disjoint G.val (inside i.val) → B i G = 0)
    (hc : ∀ G i, B i (plant G i) - B i G ≤ min 1 (X (plant G i)-X G))
    (hcost : ∀ G ∈ A, d ≤ (∑ i : Label n b, min 1 (X (plant G i)-X G)) +
      ((2:ℝ)^(b.choose 2)-1) * ∑ i, B i G) :
    (hits X A z h).card * d ≤ 2 * (2:ℝ)^(b.choose 2) * (h+2) *
      ∑ G : Graph n, |(count b G:ℝ) - expected n b| := by
  let S := hits X A z h
  let C (G : Graph n) := clip (z-1) (h+1) (X G)
  let Y (i : Label n b) (G : Graph n) := if G ∈ S then B i G else 0
  let D (G : Graph n) (i : Label n b) := min 1 (X (plant G i)-X G)
  have hp (G : Graph n) (i : Label n b) :
      (if G ∈ S then D G i else 0) + (Y i (plant G i) - Y i G) ≤
        2 * (C (plant G i) - C G) := by
    rw [two_mul]
    apply add_le_add
    · split
      · rename_i g
        obtain ⟨hl,hr⟩ := (mem_filter.mp g).2
        exact clip_gain ⟨by linarith,by linarith⟩ (hm G i)
      exact sub_nonneg.mpr (clip_mono (hm G i))
    by_cases h1 : plant G i ∈ S
    · have hx : B i G = Y i G := by
        by_cases hg : G ∈ S
        · simp [Y,hg]
        have hu : ¬ Disjoint G.val (inside i.val) := by
          intro e
          have he : plant G i = G := Subtype.ext (sdiff_eq_self_of_disjoint e)
          exact hg (he ▸ h1)
        simp [Y,hg,hzero i G hu]
      rw [← hx,show Y i (plant G i) = B i (plant G i) by simp [Y,h1]]
      exact (hc G i).trans (clip_back (mem_filter.mp h1).2 (hm G i))
    have hy : 0 ≤ Y i G := by unfold Y; split; exact hb _ _; exact le_rfl
    rw [show Y i (plant G i) = 0 by simp [Y,h1]]
    exact le_trans (by linarith : 0 - Y i G ≤ 0) (sub_nonneg.mpr (clip_mono (hm G i)))
  have post (i : Label n b) :
      ∑ G, (Y i (plant G i) - Y i G) = ((2:ℝ)^(b.choose 2)-1)*∑ G, Y i G := by
    rw [sum_sub_distrib,law,sub_mul,one_mul]
    congr 2
    apply sum_congr rfl
    intro G _
    split
    · rfl
    rename_i e
    simp [Y,hzero i G e]
  have hu := sum_le_sum (s := univ) (fun G _ => sum_le_sum (s := univ) (fun i _ => hp G i))
  simp only [sum_add_distrib,← mul_sum] at hu
  rw [sum_comm (f := fun G i => Y i (plant G i) - Y i G)] at hu
  simp only [post,← mul_sum] at hu
  rw [sum_comm (f := fun i G => Y i G),density_ratio b C] at hu
  have he : (S.card:ℝ)*d ≤ (∑ G, ∑ i, if G ∈ S then D G i else 0) +
      ((2:ℝ)^(b.choose 2)-1) * ∑ G, ∑ i, Y i G := by
    simp only [Y,← ite_sum_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [mul_sum,← sum_add_distrib]
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro G g
    exact hcost G (mem_filter.mp g).1
  apply (he.trans hu).trans
  rw [mul_assoc (2:ℝ) _ (h+2),mul_assoc, mul_assoc _ (h+2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro G _
  rw [mul_comm (h+2)]
  apply mul_le_mul (le_abs_self _) _ _ (abs_nonneg _)
  · exact (min_le_left _ _).trans (by linarith)
  exact le_min (by linarith) (le_max_right _ _)
end Response.Zigzag

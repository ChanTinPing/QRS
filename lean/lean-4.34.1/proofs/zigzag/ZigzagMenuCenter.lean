module

public import ZigzagTopVariation
public import Response.Zigzag.Location
@[expose] public section

/-! A deterministic reference root for the high phase. The upper gap
is 15/4, so the sign test works all the way down to phase 1/3. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Root
variable {n a : ℕ} {K L : ℝ}

def segment (n a : ℕ) := Set.Icc (atGap n a (9/4)) (atGap n a (15/4))

theorem segment_narrow (hn : 0 < n) (ha : 50 ≤ a) (h : K ∈ segment n a) :
    narrow n a K := by
  have hl := narrow_gap hn ha (by norm_num : (2:ℝ) ≤ 9/4) (by norm_num)
  have hu := narrow_gap hn ha (by norm_num : (2:ℝ) ≤ 15/4) (by norm_num)
  have ht : (50:ℝ) ≤ a := by exact_mod_cast ha
  exact ⟨⟨ha,hl.1.pos.trans_le h.1,(mul_le_mul_of_nonneg_left h.2 (by linarith)).trans hu.1.low,
    hl.1.high.trans (mul_le_mul_of_nonneg_left h.1 (by linarith))⟩,
    (mul_le_mul_of_nonneg_left h.2 (by linarith)).trans hu.2⟩

theorem base_side (hn : 4*a ≤ n) (hk : Bracket n a K) (hl : Bracket n a L) :
    Root.base n a K - Root.base n a L ≤ |K-L| * Tilt.slope n a := by
  have he := Tilt.compare hk hl hn (q:=0) (by simp)
  unfold Root.base termWeight at *
  rw [← exp_add,exp_le_exp] at he
  rw [log_exp,log_exp]
  linarith only [he]

theorem base_zero (hn : 0 < n) (ha : 50 ≤ a) (hn' : 4*a ≤ n)
    (hl : Root.base n a (atGap n a (9/4)) < 0)
    (hu : 0 < Root.base n a (atGap n a (15/4))) :
    ∃ K ∈ segment n a, Root.base n a K = 0 := by
  have ht : (50:ℝ) ≤ a := by exact_mod_cast ha
  have he : atGap n a (9/4) ≤ atGap n a (15/4) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith : 0 < (a:ℝ)-15/4) (by linarith)
  have hc : ContinuousOn (Root.base n a) (segment n a) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := ⟨Tilt.slope n a,slope_nn _ _⟩) ?_).continuousOn
    intro x hx y hy
    have hk := (segment_narrow hn ha hx).1
    have hj := (segment_narrow hn ha hy).1
    rw [Real.dist_eq,Real.dist_eq,mul_comm,abs_le]
    have h := base_side hn' hj hk
    rw [abs_sub_comm] at h
    exact ⟨by rw [← neg_sub (Root.base n a y)]; exact neg_le_neg h,base_side hn' hk hj⟩
  exact intermediate_value_Icc he hc ⟨hl.le,hu.le⟩

def center (n a : ℕ) :=
  if h : ∃ K ∈ segment n a, Root.base n a K = 0 then h.choose else 0

variable {u A : ℕ → ℕ} {δ : ℝ}

theorem center_spec (h : Peak u A δ) (hd : 1/3 ≤ δ) (hd' : δ ≤ 1) :
    ∀ᶠ i in atTop, center (u i) (A i) ∈ segment (u i) (A i) ∧
      Root.base (u i) (A i) (center (u i) (A i)) = 0 := by
  have hl : -1 + (9/4+δ-1)/(2/log 2) < 0 := by
    rw [div_div_eq_mul_div]
    nlinarith [Real.log_two_lt_d9,base_pos]
  have hu : 0 < -1 + (15/4+δ-1)/(2/log 2) := by
    rw [div_div_eq_mul_div]
    nlinarith [Real.log_two_gt_d9,base_pos]
  filter_upwards [Root.regular h (by norm_num : (2:ℝ) ≤ 9/4) (by norm_num),Root.enough h,
    (Root.limit h (by norm_num : (2:ℝ) ≤ 9/4) (by norm_num)).eventually (gt_mem_nhds hl),
    (Root.limit h (by norm_num : (2:ℝ) ≤ 15/4) (by norm_num)).eventually (lt_mem_nhds hu)]
      with i hi hh lo up
  have hn : (0:ℝ) < u i := by exact_mod_cast hi.1
  have ha := hi.2.1
  rw [div_lt_iff₀ hn,zero_mul] at lo
  rw [lt_div_iff₀ hn,zero_mul] at up
  have hh' : 4*A i ≤ u i := by nlinarith
  have hz := base_zero hi.1 ha hh' lo up
  unfold center
  rw [dite_eq_left hz]
  exact hz.choose_spec

#print axioms center_spec
end Response.Zigzag.Replica.MenuAnchor

module

public import ZigzagMenuErrors
public import ZigzagProfileReady
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

open Root Mixed

theorem base_monotone {K L : ℝ} (hk : Bracket n a K) (hl : Bracket n a L)
    (hs : steep n a) (he : K ≤ L) : Root.base n a K ≤ Root.base n a L := by
  have h := residual_rise hk hl hs (q:=0) (by simp) he
  rw [← log_le_log_iff (by unfold termWeight; positivity) (by unfold termWeight; positivity),
    log_mul (by positivity) (by unfold termWeight; positivity), log_exp] at h
  unfold Root.base
  linarith only [he,h]

theorem gap_window (h : Peak u A δ) (hd : 1/3 ≤ δ) (hd' : δ ≤ 1) (hd1 : d < 1) :
    ∀ᶠ i in atTop, ∀ k : ℕ, narrow (u i) (A i) k →
    |(k:ℝ)-center (u i) (A i)| ≤ (u i:ℝ)^d →
    |fullGap (u i) (A i) k - gapLimit δ| ≤ 0.001 := by
  let l := gapLimit δ-0.001
  let g := gapLimit δ+0.001
  let v := 0.001/(2*(2/log 2))
  have hx : 2.8 < 2/log 2 := (lt_div_iff₀ base_pos).mpr (by linarith [Real.log_two_lt_d9])
  have hy : 2/log 2 < 3 := (div_lt_iff₀ base_pos).mpr (by linarith [Real.log_two_gt_d9])
  have hl : 2 ≤ l := by unfold l gapLimit; linarith
  have hg : g ≤ 4 := by unfold g gapLimit; linarith
  have hu : l ≤ g := by unfold l g; linarith
  have hv : 0 < v := by unfold v; have := base_pos; positivity
  have h₁ := Root.limit h hl (hu.trans hg)
  have h₂ := Root.limit h (hl.trans hu) hg
  rw [show -1+(l+δ-1)/(2/log 2) = -(2*v) by unfold l gapLimit v; field_simp; ring] at h₁
  rw [show -1+(g+δ-1)/(2/log 2) = 2*v by unfold g gapLimit v; field_simp; ring] at h₂
  have hn := OrderAt.base h.large
  have he := ((hn.power d).mul (Tilt.slow h)).smaller
    ((OrderAt.fixed h.large hv).mul hn) h.large (by linarith)
  filter_upwards [Root.regular h hl (hu.trans hg),Root.enough h,center_spec h hd hd',
    h₁.eventually (gt_mem_nhds (show -(2*v) < -v by linarith)),
    h₂.eventually (lt_mem_nhds (show v < 2*v by linarith)),he,Mixed.eventual_steep h]
    with i hi hh hc lo up he' hs
  intro k hk ht
  have hp : (0:ℝ) < u i := by exact_mod_cast hi.1
  have ha := hi.2.1
  have ha' : (50:ℝ) ≤ A i := by exact_mod_cast ha
  have hh' : 4*A i ≤ u i := by nlinarith
  rw [div_lt_iff₀ hp] at lo
  rw [lt_div_iff₀ hp] at up
  have hc' := (segment_narrow hi.1 ha hc.1).1
  have hb := (base_side hh' hk.1 hc').trans_lt
    ((mul_le_mul_of_nonneg_right ht (slope_nn _ _)).trans_lt he')
  rw [abs_sub_comm] at ht
  have hb' := (base_side hh' hc' hk.1).trans_lt
    ((mul_le_mul_of_nonneg_right ht (slope_nn _ _)).trans_lt he')
  have hL : atGap (u i) (A i) l < k := by
    by_contra! ht'
    linarith only [hc.2,lo,hb',base_monotone hk.1
      (narrow_gap hi.1 ha hl (hu.trans hg)).1 hs ht']
  have hU : (k:ℝ) < atGap (u i) (A i) g := by
    by_contra! ht'
    linarith only [hc.2,up,hb,base_monotone
      (narrow_gap hi.1 ha (hl.trans hu) hg).1 hk.1 hs ht']
  rw [atGap,div_lt_iff₀ (by linarith : 0 < (A i:ℝ)-l)] at hL
  rw [atGap,lt_div_iff₀ (by linarith : 0 < (A i:ℝ)-g)] at hU
  have h' : l < (A i:ℝ)-(u i:ℝ)/k ∧ (A i:ℝ)-(u i:ℝ)/k < g := by
    rw [lt_sub_comm,sub_lt_comm,div_lt_iff₀ hk.1.pos,lt_div_iff₀ hk.1.pos]
    constructor <;> linarith
  unfold l g at h'
  unfold fullGap
  rw [abs_le]
  constructor <;> linarith only [h'.1,h'.2]

#print axioms gap_window
end Response.Zigzag.Replica.MenuAnchor

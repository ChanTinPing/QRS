module

public import Response.ER.Sandwich
@[expose] public section
open Finset Real Filter
open scoped Topology
noncomputable section
namespace Response.ER.Fixed
variable {k n : ℕ} {b d γ : ℝ}

theorem expectations (hn : 1 ≤ n) (d : ℝ) :
    ((pairs n).card:ℝ) * (d/n) = d * (n-1) / 2 := by
  have hp : 0 < (n:ℝ) := by positivity
  have hh := congrArg (fun x : ℕ => (x:ℝ)) (pairs_size n)
  push_cast [hn] at hh
  field_simp
  linear_combination d * hh

theorem finite (hd : 0 ≤ d) (hb : 0 ≤ b) (hg : 0 < γ) (hn : 1 ≤ n)
    (h : d+1 ≤ n) (hb' : b ≤ n) (hγ : b+2 ≤ γ*n) :
    chance k n d ∈ Set.Icc (0:ℝ) 1 ∧
    (d + 4*γ ≤ b → colorProb k n b ≤ chance k n d + (b/γ^2)/n) ∧
    (b + 4*γ ≤ d → chance k n d ≤ colorProb k n b + (b/γ^2)/n) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hp : b/n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hn').mpr hb'⟩
  let a := ⌊d*n/2⌋₊
  have h₁ : (a:ℝ) ≤ d*n/2 := Nat.floor_le (by positivity)
  have h₂ : d*n/2 < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have ha : a ≤ (pairs n).card := by
    have hh := expectations hn (n:ℝ)
    rw [div_self hn'.ne',mul_one] at hh
    have he : (a:ℝ) ≤ (pairs n).card := by nlinarith
    exact_mod_cast he
  have h₃ := sandwich (good_anti k n) (good_bounds k n) ha hp (r := γ*n) (by positivity)
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc : ((pairs n).card:ℝ)*(b/n)*(1-b/n)/(γ*n)^2 ≤ (b/γ^2)/n := by
    rw [expectations hn]
    calc
      _ ≤ b*n/(γ*n)^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        apply (mul_le_of_le_one_right (div_nonneg (mul_nonneg hb (sub_nonneg.mpr hn₁)) (by norm_num))
          (sub_le_self 1 hp.1)).trans
        nlinarith
      _ = _ := by field_simp
  rw [color_coin,min_eq_right (max_le zero_le_one hp.2),max_eq_right hp.1]
  refine ⟨bounds _ (good_bounds k n) _,fun h₄ => (h₃.1 ?_).trans (add_le_add_right hc _),
    fun h₄ => (h₃.2 ?_).trans (add_le_add_right hc _)⟩
  · rw [expectations hn]
    nlinarith
  rw [expectations hn]
  nlinarith
theorem transfer (hd : 0 ≤ d) (hb : 0 ≤ b) (hg : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, chance k n d ∈ Set.Icc (0:ℝ) 1 ∧
    (d + 4*γ ≤ b → colorProb k n b ≤ chance k n d + (b/γ^2)/n) ∧
    (b + 4*γ ≤ d → chance k n d ≤ colorProb k n b + (b/γ^2)/n) := by
  have big (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1,big (d+1),big b,big ((b+2)/γ)] with n hn h h' h''
  exact finite hd hb hg hn h h' (by rw [mul_comm]; exact (div_le_iff₀ hg).mp h'')

theorem below (hd : 0 ≤ d) (hdb : d < b)
    (h : Tendsto (fun n => colorProb k n b) atTop (𝓝 1)) :
    Tendsto (fun n => chance k n d) atTop (𝓝 1) := by
  let γ := (b-d)/4
  have hg : 0 < γ := by unfold γ; linarith
  have hs := h.sub (tendsto_const_div_atTop_nhds_zero_nat (b/γ^2))
  rw [sub_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs tendsto_const_nhds
  · filter_upwards [transfer (k := k) hd (hd.trans hdb.le) hg] with n h'
    exact sub_le_iff_le_add.mpr (h'.2.1 (by unfold γ; linarith))
  exact Eventually.of_forall fun n => (bounds _ (good_bounds k n) _).2

theorem above (hb : 0 ≤ b) (hbd : b < d)
    (h : Tendsto (fun n => colorProb k n b) atTop (𝓝 0)) :
    Tendsto (fun n => chance k n d) atTop (𝓝 0) := by
  let γ := (d-b)/4
  have hg : 0 < γ := by unfold γ; linarith
  have hs := h.add (tendsto_const_div_atTop_nhds_zero_nat (b/γ^2))
  rw [add_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
  · exact Eventually.of_forall fun n => (bounds _ (good_bounds k n) _).1
  filter_upwards [transfer (k := k) (hb.trans hbd.le) hb hg] with n h'
  exact h'.2.2 (by unfold γ; linarith)
end Response.ER.Fixed

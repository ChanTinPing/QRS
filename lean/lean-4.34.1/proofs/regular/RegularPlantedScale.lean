module

public import RegularPlantedTemplates
@[expose] public section

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

variable {α W A : Type} {l : Filter α} {N : α → ℕ} (hn : Tendsto N l atTop)
    {H : α → W → ℕ} {π : W → ℝ}
    (freq : ∀ w, Tendsto (fun i => (H i w:ℝ) / N i) l (𝓝 (π w)))

include hn in
private theorem falling {f : α → ℕ} {z : ℝ}
    (hf : Tendsto (fun i => (f i:ℝ)/N i) l (𝓝 z)) (r : ℕ) :
    Tendsto (fun i => ((f i).descFactorial r:ℝ) / (N i:ℝ)^r) l (𝓝 (z^r)) := by
  have h (j : ℕ) : Tendsto (fun i => ((f i:ℝ) - j)/N i) l (𝓝 z) := by
    have e := (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hn)).const_mul (j:ℝ)
    simpa only [Function.comp_apply,← div_eq_mul_inv,mul_zero,sub_zero,sub_div]
      using hf.sub e
  have e := tendsto_finsetProd (f:=fun (j : ℕ) i => ((f i:ℝ)-j)/N i) (range r) (fun j _ => h j)
  simpa only [prod_div_distrib,prod_const,card_range,fresh_eq,fresh] using e

include hn in
private theorem truncation {f : α → ℕ} {z : ℝ}
    (hf : Tendsto (fun i => (f i:ℝ)/N i) l (𝓝 z))
    (hz : z = 0 → ∀ᶠ i in l, f i = 0) (u : ℕ) :
    Tendsto (fun i => (N i:ℝ) * ((f i - u:ℕ) : ℝ)⁻¹) l (𝓝 z⁻¹) := by
  by_cases zero : z = 0
  · rw [zero,inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz zero] with i hi
    simp [hi]
  have e := (tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hn)).const_mul (u:ℝ)
  have low := hf.sub e
  rw [mul_zero,sub_zero] at low
  have h : Tendsto (fun i => ((f i - u : ℕ) : ℝ) / N i) l (𝓝 z) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low hf ?_ ?_
    · filter_upwards with i
      simp only [Function.comp_apply,← div_eq_mul_inv,← sub_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      by_cases h : u ≤ f i
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
        exact sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge h))
    · exact Eventually.of_forall fun i => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)
  simpa only [inv_div,← div_eq_mul_inv] using h.inv₀ zero

variable [Fintype W] [DecidableEq A] {d : ℕ} {rev : A → A}
    {port : W → Fin d → A} {p : A → ℝ}
    (hπ : ∀ w, 0 ≤ π w)
    (hport : ∀ w i, (∑ z, π z * letterCounts port z (rev (port w i))) = d*p (port w i))
    (support : ∀ᶠ i in l, ∀ w, π w = 0 → H i w = 0)

include hn freq hπ hport support in
private theorem edge_tendsto (r : ℕ) (z : Formula W) (hz : z ∈ edgeFormulas rev port p r) :
    Tendsto (fun i => z.1 (N i) (H i)) l (𝓝 z.2) := by
  induction r generalizing z with
  | zero =>
    rw [edgeFormulas,mem_singleton] at hz
    subst z
    exact tendsto_const_nhds
  | succ r ih =>
    rw [edgeFormulas,mem_insert] at hz
    rcases hz with rfl|hz
    · exact tendsto_const_nhds
    obtain ⟨⟨⟨w,j,u⟩,q⟩,mem,rfl⟩ := mem_image.mp hz
    have tail := ih q (mem_product.mp mem).2
    let a := rev (port w j)
    let f (i) := joinedCounts port (H i) a
    have changeFreq : Tendsto (fun i => (f i:ℝ)/N i) l (𝓝 (d*p (port w j))) := by
      rw [← hport w j]
      have h := tendsto_finsetSum (s:=univ) (fun z _ =>
        (freq z).mul_const (letterCounts port z a:ℝ))
      simpa only [f,a,joinedCounts,Nat.cast_sum,Nat.cast_mul,sum_div,div_mul_eq_mul_div] using h
    have zero (h : d*p (port w j) = 0) : ∀ᶠ i in l, f i = 0 := by
      have eq := (hport w j).trans h
      have all := (sum_eq_zero_iff_of_nonneg (fun z _ =>
        mul_nonneg (hπ z) (Nat.cast_nonneg _))).mp eq
      filter_upwards [support] with i hi
      refine sum_eq_zero fun z hz => ?_
      rcases mul_eq_zero.mp (all z hz) with hπ|he
      · rw [hi _ hπ,zero_mul]
      · rw [show letterCounts port z a = 0 from Nat.cast_eq_zero.mp he,mul_zero]
    have lead := truncation hn changeFreq zero u.val
    rw [mul_inv_rev,← div_eq_mul_inv] at lead
    exact lead.mul tail

include hn freq hπ hport support in
theorem formula_tendsto [DecidableEq W] (r : ℕ) (z : Formula W) (hz : z ∈ formulas rev port π p r) :
    Tendsto (fun i => z.1 (N i) (H i)) l (𝓝 z.2) := by
  obtain ⟨⟨c,q⟩,mem,rfl⟩ := mem_image.mp hz
  let t := ∑ w, (c w).val
  have e := edge_tendsto hn freq hπ hport support _ q (mem_product.mp mem).2
  have v := tendsto_finsetProd (s:=univ) (fun w _ => falling hn (freq w) (c w).val)
  have one : Tendsto (fun i => (N i:ℝ)/N i) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact (div_self (by positivity)).symm
  have u := falling hn one t
  rw [one_pow] at u
  have b := (v.mul e).div u one_ne_zero
  rw [div_one] at b
  refine b.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Pi.div_apply,assemble,prod_div_distrib,prod_pow_eq_pow_sum,t]
  field_simp

end Response.Regular.PairingLimit.Planted

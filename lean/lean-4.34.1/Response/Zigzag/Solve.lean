module

public import Response.Zigzag.Tilt
@[expose] public section
open Filter Real Finset
open scoped Topology Classical
noncomputable section
namespace Response.Zigzag.Tilt
variable {b : ℕ} {t : ℝ}

def test (b : ℕ) (t y : ℝ) := ∑ i ∈ Ico 1 b, ((i:ℝ)-t)*monomial y i

theorem extreme (k : ℕ) (hk : k ∈ Ico 1 b) (r : ℝ)
    (hr : ∀ i ∈ Ico 1 b, i ≠ k → ((i:ℝ)-k)*r < 0) :
    Tendsto (fun y => test b t (r*y) / exp (k*(r*y))) atTop (𝓝 (((k:ℝ)-t)/d k)) := by
  let g (i : ℕ) := if i = k then ((k:ℝ)-t)/d k else 0
  have he (i : ℕ) (hi : i ∈ Ico 1 b) :
      Tendsto (fun y => ((i:ℝ)-t)*monomial (r*y) i / exp (k*(r*y))) atTop (𝓝 (g i)) := by
    have eq (y : ℝ) : ((i:ℝ)-t)*monomial (r*y) i / exp (k*(r*y)) =
        (((i:ℝ)-t)/d i) * exp (((i:ℝ)-k)*r*y) := by
      rw [show ((i:ℝ)-k)*r*y = i*(r*y)-k*(r*y) by ring,exp_sub]
      unfold monomial
      ring
    simp_rw [eq]
    by_cases h : i = k
    · subst i
      simp [g]
    have h' := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (hr i hi h))).const_mul (((i:ℝ)-t)/d i)
    simpa only [Function.comp_def,id_eq,g,ite_eq_right h,mul_zero] using h'
  have hs := tendsto_finsetSum _ he
  simp only [g,sum_ite_eq',hk,ite_true] at hs
  simp only [test,sum_div]
  exact hs

theorem solve (ht : 1 < t) (ht' : t < b-1) (hb : 2 ≤ b) :
    ∃ y, (∑ i ∈ Ico 1 b, (i:ℝ) * p b y i) = t := by
  have h1 : ∃ y, test b t y < 0 := by
    have he := extreme (t := t) 1 (mem_Ico.mpr ⟨le_rfl,hb⟩) (-1) (by
      intro i hi hn
      have hv : (1:ℝ) < i := by exact_mod_cast (show 1 < i by simp at hi; omega)
      push_cast; linarith)
    obtain ⟨y,hy⟩ := (he.eventually (gt_mem_nhds
      (div_neg_of_neg_of_pos (by simpa using sub_neg.mpr ht : (1:ℕ)-t < 0) (d_pos 1)))).exists
    rw [div_lt_iff₀ (exp_pos _),zero_mul] at hy
    exact ⟨_,hy⟩
  have h2 : ∃ y, 0 < test b t y := by
    have he := extreme (t := t) (b := b) (b-1) (by simp; omega) 1 (by
      intro i hi hn
      have hv : (i:ℝ) < ((b-1:ℕ):ℝ) := by exact_mod_cast (show i < b-1 by simp at hi; omega)
      linarith)
    have hc : t < ((b-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]; exact ht'
    obtain ⟨y,hy⟩ := (he.eventually (lt_mem_nhds (div_pos (sub_pos.mpr hc) (d_pos _)))).exists
    rw [lt_div_iff₀ (exp_pos _),zero_mul] at hy
    exact ⟨_,hy⟩
  obtain ⟨a,ha⟩ := h1
  obtain ⟨z,hz⟩ := h2
  have hc : Continuous (test b t) := by unfold test monomial; fun_prop
  obtain ⟨y,hy⟩ := intermediate_value_univ a z hc (show (0:ℝ) ∈ Set.Icc _ _ from ⟨ha.le,hz.le⟩)
  refine ⟨y,?_⟩
  simp only [p,← mul_div_assoc,← sum_div]
  apply (div_eq_iff (z_pos hb y).ne').mpr
  simp only [test,sub_mul,sum_sub_distrib,← mul_sum] at hy
  exact sub_eq_zero.mp hy
end Response.Zigzag.Tilt

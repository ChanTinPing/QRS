module

public import Response.SATModel.Bridge
public import Response.SATModel.Differential
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
@[expose] public section

/-!
# The moment metric and the density of honest probes

Vectors use coordinates h(j+1) / √(j+1), starting at zero in Lean.
A probe is a strict survival s, including s=1. Its hit is 1-s.
Uniqueness of the power series uses only the real interval 0 < r < 1.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset Filter
open ER (Law UnitInterval)
open scoped Topology RealInnerProductSpace

theorem vanish_first {f : ℕ → ℝ}
    (hf : ∀ r : ℝ, 0 < r → r < 1 → HasSum (fun n => f n * r^n) 0) :
    f 0 = 0 := by
  have tail (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
      HasSum (fun n => f (n+1)*r^(n+1)) (-f 0) := by
    simpa using (hasSum_nat_add_iff' 1).2 (hf r h0 h1)
  let b (n : ℕ) := ‖f (n+1)*(1/2:ℝ)^(n+1)‖
  have hs : Summable b := (tail (1/2) (by norm_num) (by norm_num)).summable.norm
  have hl : Tendsto (fun r : ℝ => 2*r*(∑' n,b n)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((h.const_mul (2:ℝ)).mul_const (∑' n,b n))
  suffices h : ‖-f 0‖ ≤ 0 by simpa using h
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with r h0 h1
  change 0 < r at h0
  change r < 1/2 at h1
  have ht := tail r h0 (by linarith)
  rw [← ht.tsum_eq,← tsum_mul_left]
  apply (norm_tsum_le_tsum_norm ht.summable.norm).trans
  apply ht.summable.norm.tsum_le_tsum _ (hs.mul_left (2*r))
  intro n
  unfold b
  simp only [norm_mul,pow_succ]
  simp only [norm_pow,Real.norm_of_nonneg h0.le,
    Real.norm_of_nonneg (show (0:ℝ)≤1/2 by norm_num)]
  have hv := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le h1.le n) (norm_nonneg (f (n+1)))) h0.le
  linarith

theorem vanish_series {f : ℕ → ℝ}
    (hf : ∀ r : ℝ, 0 < r → r < 1 → HasSum (fun n => f n * r^(n+1)) 0)
    (k : ℕ) : f k = 0 := by
  have he (i : ℕ) : ∀ r : ℝ, 0 < r → r < 1 → HasSum (fun n => f (n+i) * r^n) 0 := by
    induction i with
    | zero =>
      intro r hr hr'
      have h := (hf r hr hr').div_const r
      simpa [pow_succ,← mul_assoc,hr.ne'] using h
    | succ i ih =>
      have hz := vanish_first (f := fun n => f (n+i)) ih
      rw [zero_add] at hz
      intro r hr hr'
      have h := ((hasSum_nat_add_iff' 1).2 (ih r hr hr')).div_const r
      simpa [pow_succ,← mul_assoc,hr.ne',hz,add_assoc,add_comm 1 i] using h
  simpa using vanish_first (f := fun n => f (n+k)) (he k)

theorem series_ext {f g : ℕ → ℝ} {F : ℝ → ℝ}
    (hf : ∀ r : ℝ, 0 < r → r < 1 → HasSum (fun n => f n * r^(n+1)) (F r))
    (hg : ∀ r : ℝ, 0 < r → r < 1 → HasSum (fun n => g n * r^(n+1)) (F r))
    (k : ℕ) : f k = g k := by
  apply sub_eq_zero.mp
  refine vanish_series (f := fun i => f i - g i) ?_ k
  intro r hr hr'
  simpa only [sub_mul,sub_self] using (hf r hr hr').sub (hg r hr hr')

abbrev Space := lp (fun _ : ℕ => ℝ) 2
abbrev Probe := {t : UnitInterval // 0 < t.val}

def coord (x : Space) (n : ℕ) := x n * √((n:ℝ)+1)

theorem coord_inner (x y : Space) :
    HasSum (fun n => coord x n * coord y n / ((n:ℝ)+1)) ⟪x,y⟫ := by
  refine (lp.hasSum_inner (𝕜 := ℝ) x y).congr_fun fun n => ?_
  rw [Real.inner_apply,coord,coord,div_eq_iff (by positivity)]
  linear_combination ((x n)*(y n))* Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity)

def atom (s : Probe) : Space :=
  ⟨fun n => (1 - s.val.val)^(n+1) / √((n:ℝ)+1), by
    apply memℓp_gen
    have h0 := sub_nonneg.mpr s.val.property.2
    have ht : |(1-s.val.val)^2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_of_le_one h0 (sub_le_self _ s.val.property.1)
        (show 1≤2 by decide)).trans_lt (by simpa using sub_lt_self (1:ℝ) s.property)
    have hs := (hasSum_pow_div_log_of_abs_lt_one ht).summable
    refine hs.congr (fun n => ?_)
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,
      sq_abs,div_pow,Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity)]
    rw [← pow_mul,Nat.mul_comm,pow_mul]⟩

@[simp] theorem coord_atom (s : Probe) (n : ℕ) :
    coord (atom s) n = (1 - s.val.val)^(n+1) :=
  div_mul_cancel₀ _ (Real.sqrt_pos.mpr (show (0:ℝ) < n+1 by positivity)).ne'

theorem atom_inner (p q : Probe) : ⟪atom p,atom q⟫ = hitCost p.val q.val := by
  have hp := sub_nonneg.mpr p.val.property.2
  have hq := sub_nonneg.mpr q.val.property.2
  have ht : |(1-p.val.val)*(1-q.val.val)| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hp hq)]
    exact (mul_le_of_le_one_right hp (sub_le_self _ q.val.property.1)).trans_lt
      (sub_lt_self _ p.property)
  apply (coord_inner _ _).unique
  simpa only [coord_atom,mul_pow,hitCost] using hasSum_pow_div_log_of_abs_lt_one ht

def point (r : ℝ) (h0 : 0 < r) (h1 : r < 1) : Probe :=
  ⟨⟨1-r,sub_nonneg.mpr h1.le,sub_le_self _ h0.le⟩,sub_pos.mpr h1⟩

theorem separates {x : Space} (h : ∀ p, ⟪x,atom p⟫ = 0) : x = 0 := by
  have ht (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
      HasSum (fun n => (coord x n / ((n:ℝ)+1)) * r^(n+1)) 0 := by
    have hu := coord_inner x (atom (point r h0 h1))
    rw [h] at hu
    apply hu.congr_fun
    intro n
    rw [coord_atom]
    simp only [point,sub_sub_cancel]
    ring
  apply lp.ext
  funext n
  have he := vanish_series (f := fun n => coord x n / ((n:ℝ)+1)) ht n
  simpa [coord,(show (n:ℝ)+1 ≠ 0 by positivity),
    (show √((n:ℝ)+1) ≠ 0 by positivity)] using he

theorem dense_atoms : DenseRange (Bridge.combine atom) := by
  let S := (Bridge.combine atom).range
  change Dense (S : Set Space)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  apply separates
  intro p
  apply (S.topologicalClosure.mem_orthogonal' x).mp hx
  apply S.le_topologicalClosure
  exact ⟨Finsupp.single p 1,Bridge.unit _ _⟩

#print axioms dense_atoms
end Response.SATModel.Field

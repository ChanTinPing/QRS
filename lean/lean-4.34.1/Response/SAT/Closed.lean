module

public import Response.SAT.Reflect
@[expose] public section
open Filter Finset Real
open scoped Topology
noncomputable section
namespace Response.SAT.Reflection
open Disk Observation
variable {ι : Type} [Fintype ι] {K : ι → ι → ℝ}

theorem closed (h : Positive K) (u v : ι → ℝ) (ha : ∀ i j, |dot u v i j| ≤ 1) :
    Positive (fun i j => (logCost (1-dot u v i j)+dot u v i j)*K i j) := by
  intro c
  let f := fun (t : ℝ) i j => dot (fun k => t*u k) (fun k => t*v k) i j
  have hc : Continuous (fun t => ∑ i, ∑ j, c i*c j*
      ((logCost (1-f t i j)+f t i j)*K i j)) := by
    have hl : Continuous logCost := continuous_mul_log
    unfold f dot
    fun_prop
  have ht := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  simp only [f, dot, one_mul] at ht
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  refine interior h (fun k => t*u k) (fun k => t*v k) ?_ c
  intro i j
  have he : f t i j = t^2 * dot u v i j := by unfold f dot; ring
  change |f t i j| < 1
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_right (sq_nonneg _) (ha i j)).trans_lt (pow_lt_one₀ ht.1.le ht.2 (by decide))

def skew (a b : ℝ) := (a-b)/(a+b)
def prod (a b : ℝ) := a*b/(a+b)
def size (a b : ℝ) := skew a b ^ 2 + 2*prod a b ^ 2

theorem size_lt {a b : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    size a b < 1 := by
  have h := mul_pos ha.1 hb.1
  have hk := (mul_le_of_le_one_right ha.1.le hb.2).trans ha.2
  have hs := add_pos ha.1 hb.1
  unfold size skew prod
  field_simp
  nlinarith only [h,mul_le_of_le_one_right h.le hk]

theorem size_le {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    size a b ≤ 1 := by
  rcases ha.1.eq_or_lt with he|ha'
  · subst a
    rcases hb.1.eq_or_lt with he|hr
    · subst b; norm_num [size,skew,prod]
    simp [size,skew,prod,hr.ne']
  rcases hb.1.eq_or_lt with he|hb'
  · subst b; simp [size,skew,prod,ha'.ne']
  exact (size_lt ⟨ha',ha.2⟩ ⟨hb',hb.2⟩).le

def ang (a b : ι → ℝ) := dot (fun i => skew (a i) (b i)) (fun i => prod (a i) (b i))
omit [Fintype ι] in
theorem inner (a b : ι → ℝ) (i j : ι) :
    2*|ang a b i j| ≤ size (a i) (b i)+size (a j) (b j) := by
  simp only [ang,dot,size]
  have h (x y z w : ℝ) : 2*|x*y + 2*(z*w)| ≤ x^2 + 2*z^2 + (y^2 + 2*w^2) := by
    rcases le_total 0 (x*y+2*(z*w)) with h|h
    · rw [abs_of_nonneg h]
      nlinarith only [sq_nonneg (x-y),sq_nonneg (z-w)]
    rw [abs_of_nonpos h]
    nlinarith only [sq_nonneg (x+y),sq_nonneg (z+w)]
  exact h _ _ _ _
end Response.SAT.Reflection

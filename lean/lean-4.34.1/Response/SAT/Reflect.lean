module

public import Response.SAT.Kernel
public import Response.Observation.Series
@[expose] public section
open Filter Finset Real
open scoped Topology
noncomputable section
namespace Response.SAT.Reflection
open Disk Observation
variable {ι : Type} [Fintype ι] {K L : ι → ι → ℝ}

theorem add (h : Positive K) (g : Positive L) :
    Positive (fun i j => K i j + L i j) := by
  intro c
  simp only [mul_add,sum_add_distrib]
  exact add_nonneg (h c) (g c)

theorem weight (h : Positive K) {r : ℝ} (hr : 0 ≤ r) :
    Positive (fun i j => r*K i j) := by
  intro c
  simpa only [mul_sum,mul_comm,mul_left_comm,mul_assoc] using mul_nonneg hr (h c)

def dot (u v : ι → ℝ) (i j : ι) := u i*u j + 2*(v i*v j)

theorem power (h : Positive K) (u v : ι → ℝ) (n : ℕ) :
    Positive (fun i j => dot u v i j ^ n * K i j) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hp := add (ih.scale u) (weight (ih.scale v) zero_le_two)
    simp only [pow_succ,dot,add_mul,mul_add,mul_assoc,mul_comm,mul_left_comm] at *
    exact hp

theorem series {f : ℕ → ι → ι → ℝ} (hp : ∀ n, Positive (f n))
    (hs : ∀ i j, HasSum (fun n => f n i j) (K i j)) : Positive K := by
  intro c
  have hl := tendsto_finsetSum univ (fun i _ =>
    tendsto_finsetSum univ (fun j _ => ((hs i j).mul_left (c i*c j)).tendsto_sum_nat))
  apply ge_of_tendsto hl
  filter_upwards with n
  simp_rw [sum_comm (s := univ) (t := range n)]
  exact sum_nonneg fun k _ => hp k c

theorem reciprocal (u v : ι → ℝ) (h : ∀ i j, |dot u v i j| < 1) :
    Positive (fun i j => 1/(1-dot u v i j)) := by
  refine series (f := fun n i j => dot u v i j ^ n * 1)
    (fun n => power positive_one u v n) ?_
  intro i j
  simpa [one_div] using hasSum_geometric_of_abs_lt_one (h i j)

theorem interior_series {z : ℝ} (hz : |z| < 1) :
    HasSum (fun s : ℕ => coeff s * z^(s+2)) (logCost (1-z) + z) := by
  have hh := Real.hasSum_pow_div_log_of_abs_lt_one hz
  have ht := (hasSum_nat_add_iff' 1).mpr hh
  convert (hh.mul_left z).sub ht using 1
  · funext s
    simp only [Nat.cast_add,Nat.cast_one,pow_succ,coeff]
    field_simp
    ring
  simp [logCost]
  ring

theorem interior (h : Positive K) (u v : ι → ℝ) (ha : ∀ i j, |dot u v i j| < 1) :
    Positive (fun i j => (logCost (1-dot u v i j)+dot u v i j)*K i j) := by
  refine series (f := fun n i j => coeff n * (dot u v i j ^ (n+2)*K i j))
    (fun n => weight (power h u v _) (by unfold coeff; positivity)) ?_
  intro i j
  simpa only [mul_assoc] using (interior_series (ha i j)).mul_right (K i j)
end Response.SAT.Reflection

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Response.SAT.Disk
variable {ι : Type} [Fintype ι]

def Positive (K : ι → ι → ℝ) :=
  ∀ c : ι → ℝ, 0 ≤ ∑ i, ∑ j, c i*c j*K i j

theorem positive_one : Positive (fun _ _ : ι => 1) := by
  intro c
  simp only [mul_one,← mul_sum,← sum_mul]
  exact mul_self_nonneg _

variable {K : ι → ι → ℝ}

theorem Positive.scale (h : Positive K) (f : ι → ℝ) :
    Positive (fun i j => f i*f j*K i j) := by
  intro c
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h (fun i => c i*f i)

theorem Positive.geo (h : Positive K) (x : ι → ℝ) (hx : ∀ i, |x i| < 1) :
    Positive (fun i j => K i j / (1-x i*x j)) := by
  intro c
  have hh (i j : ι) : |x i*x j| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hx i).le).trans_lt (hx j)
  let a := fun (n : ℕ) i j => c i*c j*((x i)^n*(x j)^n*K i j)
  have he (i j : ι) : HasSum (fun n : ℕ => a n i j) (c i*c j*(K i j/(1-x i*x j))) := by
    have hg := hasSum_geometric_of_abs_lt_one (hh i j)
    simp only [div_eq_mul_inv,← mul_assoc]
    apply (hg.mul_left (c i*c j*K i j)).congr_fun
    intro n
    unfold a
    rw [mul_pow]; ring
  have hl := tendsto_finsetSum univ (fun i _ =>
    tendsto_finsetSum univ (fun j _ => (he i j).tendsto_sum_nat))
  apply ge_of_tendsto hl
  filter_upwards with n
  simp_rw [sum_comm (s := univ) (t := range n)]
  exact sum_nonneg fun k _ => h.scale (fun i => x i^k) c

theorem Positive.cauchy (h : Positive K) (u : ι → ℝ) (hu : ∀ i, 0 < u i) :
    Positive (fun i j => K i j / (u i+u j)) := by
  let x := fun i => (1-u i)/(1+u i)
  have hx (i : ι) : |x i| < 1 := by
    have hi := hu i
    rw [abs_lt]
    unfold x
    rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> linarith
  have hh := (h.geo x hx).scale (fun i => 1/(1+u i))
  have he (i j : ι) :
      1/(1+u i)*(1/(1+u j))*(K i j/(1-x i*x j)) = K i j/(u i+u j)/2 := by
    have hi := hu i
    have hj := hu j
    have hg : 1-x i*x j = 2*(u i+u j)/((1+u i)*(1+u j)) := by
      unfold x
      field_simp
      ring
    rw [hg]
    field_simp
  intro c
  have hv := hh c
  simp only [he] at hv
  have heq : ∑ i, ∑ j, c i*c j*(K i j/(u i+u j)/2) =
      (∑ i, ∑ j, c i*c j*(K i j/(u i+u j)))/2 := by
    simp only [div_eq_mul_inv, sum_mul, mul_assoc]
  rw [heq] at hv
  linarith
theorem Positive.cross {L : ι ⊕ ι → ι ⊕ ι → ℝ} (h : Positive L)
    (hs : ∀ i j, L (.inr i) (.inl j) = L (.inl j) (.inr i)) (c d : ι → ℝ) :
    2 * (∑ i, ∑ j, c i*d j*L (.inl i) (.inr j)) ≤
      (∑ i, ∑ j, c i*c j*L (.inl i) (.inl j)) +
      (∑ i, ∑ j, d i*d j*L (.inr i) (.inr j)) := by
  have he := h (Sum.elim c (fun j => -d j))
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,neg_mul,mul_neg,
    neg_neg,sum_neg_distrib,sum_add_distrib,hs] at he
  have hh : (∑ i, ∑ j, d i*c j*L (.inl j) (.inr i)) =
      ∑ i, ∑ j, c i*d j*L (.inl i) (.inr j) := by
    rw [sum_comm]
    simp only [mul_comm]
  rw [hh] at he
  linarith
end Response.SAT.Disk

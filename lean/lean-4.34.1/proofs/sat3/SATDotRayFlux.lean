module

public import SATDotRayAtom
@[expose] public section

/-! A finite energy proof for the signed Hardy factor. No divisions by v,
radial limits or infinite series occur. The last nonnegative state is
retained until the one-sided finite estimate. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Flux
open Finset
set_option maxHeartbeats 650000

def r (v : ℝ) := 2*v/(1+v)
def a (v : ℝ) := (1+v)/2
def H (v : ℝ) := coeff (bin v) (a v) v (-(a v))
def B (v : ℝ) := coeff (bin v) v v (-v)
def gain (v : ℝ) := 2/(1-v^2)

variable {v : ℝ}
theorem r_mem (hv : 0 ≤ v ∧ v < 1) : 0 ≤ r v ∧ r v < 1 := by
  have hp : 0 < 1+v := by linarith [hv.1]
  rw [r,div_lt_iff₀ hp]
  exact ⟨div_nonneg (by linarith [hv.1]) hp.le,by linarith [hv.2]⟩

theorem scaled (hv : 0 ≤ v) (s n : ℕ) :
    B v s n = r v ^ s * H v s n := by
  have hc : r v * a v = v := by
    have ht : 0 < 1+v := by positivity
    unfold r a
    field_simp
  have h := outer_series (a v) v (-(a v))
  have he : Series (bin v) v v (-v) (fun i j => r v^i * H v i j) := by
    constructor
    · intro j
      simp only [H,pow_zero,one_mul,h.init]
    · intro i
      simp only [H,h.edge,pow_succ]
      linear_combination r v ^ i * coeff (bin v) (a v) v (-(a v)) i 0 * hc
    · intro i j
      simp only [H,h.step,pow_succ]
      linear_combination r v ^ i * (coeff (bin v) (a v) v (-(a v)) i (j+1) - coeff (bin v) (a v) v (-(a v)) i j) * hc
  exact congrFun (congrFun (series_unique (outer_series _ _ _) he) s) n

def propagate (v : ℝ) (x : ℕ → ℝ) (m n : ℕ) :=
  ∑ i ∈ range m, x i * H v i n

theorem head (v : ℝ) (x : ℕ → ℝ) (m n : ℕ) :
    propagate v x (m+1) n = x 0*v^n +
      ∑ i ∈ range m, x (i+1)*H v (i+1) n := by
  rw [propagate,sum_range_succ',add_comm]
  have he : H v 0 n = v^n := ((outer_series (a v) v (-(a v))).init n).trans (bin_zero v n)
  rw [he]

def state (v : ℝ) (x : ℕ → ℝ) (m n : ℕ) :=
  2*propagate v x (m+1) n - (1+v)*propagate v (fun i => x (i+1)) m n

theorem start (v : ℝ) (x : ℕ → ℝ) (m : ℕ) : state v x m 0 = 2*x 0 := by
  have he : (∑ i ∈ range m, x (i+1)*H v (i+1) 0) =
      a v * propagate v (fun i => x (i+1)) m 0 := by
    rw [propagate,mul_sum]
    refine sum_congr rfl ?_
    intro i _
    rw [H,(outer_series _ _ _).edge]
    ring
  rw [state,head,he,a]
  ring

theorem gate_next (v : ℝ) (x : ℕ → ℝ) (m n : ℕ) :
    state v x m (n+1) = v*state v x m n -
      (1-v^2)*propagate v (fun i => x (i+1)) m n := by
  let u := fun i => x (i+1)
  have he : (∑ i ∈ range m, x (i+1)*H v (i+1) (n+1)) =
      a v * propagate v u m (n+1) - a v * propagate v u m n +
      v * ∑ i ∈ range m, x (i+1)*H v (i+1) n := by
    simp only [propagate,u,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    rw [H,(outer_series _ _ _).step]
    ring
  rw [state,state,head,head v x m n,he,pow_succ,a]
  unfold u
  ring

theorem balance (v : ℝ) (x : ℕ → ℝ) (m n : ℕ) :
    let p := propagate v x (m+1) n
    let u := propagate v (fun i => x (i+1)) m n
    state v x m (n+1)^2 + 2*(1-v^2)*(p^2+(p-u)^2) =
      state v x m n ^ 2 + 2*(1-v^2)*u^2 := by
  dsimp only
  rw [gate_next,state]
  ring

theorem budget (v : ℝ) (x : ℕ → ℝ) (m N : ℕ) :
    let p := propagate v x (m+1)
    let u := propagate v (fun i => x (i+1)) m
    state v x m N ^ 2 + 2*(1-v^2)*(∑ n ∈ range N, (p n^2+(p n-u n)^2)) =
      (2*x 0)^2 + 2*(1-v^2)*(∑ n ∈ range N, u n^2) := by
  dsimp only
  induction N with
  | zero => simp [start]
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ]
    have he := balance v x m N
    dsimp only at he
    linear_combination he+ih

theorem one_coordinate (hv : 0 ≤ v ∧ v < 1) (x : ℕ → ℝ) (m N : ℕ) :
    (∑ n ∈ range N, (propagate v x m n)^2) ≤ gain v * ∑ i ∈ range m, (x i)^2 := by
  have hp : 0 < 1-v^2 := by nlinarith [hv.1,hv.2]
  induction m generalizing x with
  | zero => simp [propagate]
  | succ m ih =>
    have h := budget v x m N
    dsimp only at h
    rw [sum_add_distrib] at h
    have h₁ := ih (fun i => x (i+1))
    have h₂ : 0 ≤ ∑ n ∈ range N,
        (propagate v x (m+1) n - propagate v (fun i => x (i+1)) m n)^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have h₃ : (1-v^2)*gain v = 2 := by unfold gain; field_simp
    rw [sum_range_succ' (fun i => x i ^ 2)]
    apply le_of_mul_le_mul_left _ (show 0 < 2*(1-v^2) by positivity)
    linarith only [sq_nonneg (state v x m N), h, mul_nonneg hp.le h₂,
      mul_le_mul_of_nonneg_left h₁ hp.le, congrArg (fun z : ℝ => z * (x 0)^2) h₃]

#print axioms scaled
#print axioms budget
#print axioms one_coordinate
end Response.SATSign.Middle.NorthFinite.Atom.Flux


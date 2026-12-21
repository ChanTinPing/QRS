module

public import SATDotRayArms
@[expose] public section

/-! A probabilistic description of the positive branch. There is no
normalization at s=0. At s=1 the reduced inner column is Bernoulli;
at t=0 the reduced outer column is geometric. Both are then updated
by the same increment. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov
open Finset

def conv (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), x j * y (n-j)

def kernel (u v : ℝ) : ℕ → ℝ
  | 0 => u
  | l+1 => (1-u)*(1-v)*v^l

def coin (p : ℝ) : ℕ → ℝ
  | 0 => p
  | 1 => 1-p
  | _+2 => 0

def geom (v : ℝ) (l : ℕ) := (1-v)*v^l

theorem split_kernel (u v : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    conv x (kernel u v) (n+1) =
      u*x (n+1) + (1-u-v)*x n + v * conv x (kernel u v) n := by
  have hh : (∑ j ∈ range n, x j * kernel u v (n+1-j)) =
      v * ∑ j ∈ range n, x j * kernel u v (n-j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show n+1-j=n-1-j+1+1 by omega,show n-j=n-1-j+1 by omega,
        kernel,kernel,pow_succ]
    ring
  unfold conv
  rw [sum_range_succ,sum_range_succ,hh,sum_range_succ]
  simp only [Nat.sub_self,show n+1-n=1 by omega,kernel,pow_zero]
  ring

theorem update {u v : ℝ} {L A : ℕ → ℕ → ℝ}
    (h : Series L u v (1-u-v) A) (s : ℕ) (c : ℝ) (n : ℕ) :
    c*A (s+1) n = conv (fun j => c*A s j) (kernel u v) n := by
  induction n with
  | zero =>
    rw [conv,sum_range_succ]
    simp [kernel,h.edge]
    ring
  | succ n ih =>
    rw [split_kernel,←ih,h.step]
    ring

theorem seed_coin {u v p : ℝ} {A : ℕ → ℕ → ℝ} (hu : u=p*(1-v))
    (hv : v < 1) (h : Series (inner v) u v (1-u-v) A) (n : ℕ) :
    (1-v)⁻¹*A 1 n = coin p n := by
  have hv' : (1-v) ≠ 0 := sub_ne_zero.mpr hv.ne'
  have e0 : A 1 0 = u := by rw [h.edge,h.init,inner]; simp
  have e1 : A 1 1 = 1-u-v := by
    rw [h.step,e0,h.init,h.init,inner,inner]
    simp
    ring
  match n with
  | 0 => rw [e0,hu,coin]; field_simp
  | 1 => rw [e1,hu,coin]; field_simp; ring
  | n+2 =>
    have hzero : A 1 (n+2) = 0 := by
      induction n with
      | zero =>
        rw [h.step,e1,h.init,h.init,inner,inner]
        simp
        ring
      | succ n ih =>
        rw [h.step,ih,h.init,h.init,inner,inner]
        ring
    rw [hzero,mul_zero,coin]

theorem seed_geom {u v : ℝ} {B : ℕ → ℕ → ℝ} (h : Series (bin v) u v (1-u-v) B)
    (n : ℕ) : (1-v)*B 0 n = geom v n := by
  rw [h.init,bin_zero,geom]

def actA (x : Arms.Idx) (s n : ℕ) :=
  (1-Arms.v x)⁻¹ * coeff (inner (Arms.v x)) (Arms.u x) (Arms.v x) (1-Arms.u x-Arms.v x) s n

def actB (x : Arms.Idx) (t n : ℕ) :=
  (1-Arms.v x) * coeff (bin (Arms.v x)) (Arms.u x) (Arms.v x) (1-Arms.u x-Arms.v x) t n

theorem actA_init (x : Arms.Idx) (n : ℕ) : actA x 1 n = coin (Arms.left x.1) n :=
  seed_coin (Arms.conditional_u x) (Arms.v_mem x).2 (inner_series _ _ _) n
theorem actB_init (x : Arms.Idx) (n : ℕ) : actB x 0 n = geom (Arms.v x) n :=
  seed_geom (outer_series _ _ _) n
theorem actA_next (x : Arms.Idx) (s n : ℕ) :
    actA x (s+1) n = conv (actA x s) (kernel (Arms.u x) (Arms.v x)) n :=
  update (inner_series _ _ _) s _ n
theorem actB_next (x : Arms.Idx) (t n : ℕ) :
    actB x (t+1) n = conv (actB x t) (kernel (Arms.u x) (Arms.v x)) n :=
  update (outer_series _ _ _) t _ n

theorem product (s t r l : ℕ) :
    branch Arms.w Arms.u Arms.v (fun i => 1-Arms.u i-Arms.v i) s t r l =
    ∑ i, Arms.w i * actA i (s+2) (r+2) * actB i t l := by
  apply sum_congr rfl
  intro i _
  have hv := sub_ne_zero.mpr (Arms.v_mem i).2.ne'
  unfold actA actB
  field_simp

#print axioms actA_init
#print axioms actB_init
#print axioms actA_next
#print axioms actB_next
#print axioms product
end Response.SATSign.Middle.NorthFinite.Atom.Markov

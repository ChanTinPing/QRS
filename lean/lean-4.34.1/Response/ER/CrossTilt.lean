module

public import Response.ER.Priced
public import Response.ER.DetChange
@[expose] public section
open Real
noncomputable section
namespace Response.ER.Reverse
open Probe (avg)
variable {I J : Type} [Fintype I] [Fintype J] (ν : Probe.Law J)
variable {x t z : ℝ} {k : ℕ} {Y V : J → ℝ} {w : ℝ → ℝ}

def tilt (k : ℕ) (w : ℝ → ℝ) (Y : J → ℝ) (x : ℝ) :=
  avg ν (fun j => w (Y j)*inv k x (Y j))

structure Weight (w : ℝ → ℝ) : Prop where
  unit : ∀ a ∈ Set.Icc (0:ℝ) 1, w a ∈ Set.Icc (0:ℝ) 1
  change : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, |w a-w b| ≤ |a-b|

theorem compare_one (h : Weight w) (hk : 2 ≤ k) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ j, Y j ∈ Set.Icc (0:ℝ) 1) (hv : ∀ j, V j ∈ Set.Icc (0:ℝ) 1) :
    |(tilt ν k w Y x - tilt ν k w V x)*inv k t z -
      (tilt ν k w Y t - tilt ν k w V t)*inv k x z| ≤
    88 * |x-t| * avg ν (fun j => |Y j-V j|) := by
  have hw (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) : |w a| ≤ 1 :=
    (abs_of_nonneg (h.unit a ha).1).le.trans (h.unit a ha).2
  have he := avg_abs ν (fun j => weighted hw h.change hk hx ht (hy j) hz (hv j))
  simp only [det,mul_sub,← mul_assoc,avg_sub,avg_right,Probe.scale] at he
  unfold tilt
  apply le_trans _ he
  apply le_of_eq
  congr 1
  ring
theorem compare_both (h : Weight w) (hk : 2 ≤ k) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ j, Y j ∈ Set.Icc (0:ℝ) 1) (hv : ∀ j, V j ∈ Set.Icc (0:ℝ) 1) :
    |tilt ν k w Y x * tilt ν k w V t - tilt ν k w Y t * tilt ν k w V x| ≤
    88 * |x-t| * avg ν (fun j => |Y j-V j|) * avg ν (fun j => w (V j)) := by
  let r := tilt ν k w Y
  let s := tilt ν k w V
  let B := 88 * |x-t| * avg ν (fun j => |Y j-V j|)
  have he (i : J) :
      |(r x-s x)*(w (V i)*inv k t (V i)) - (r t-s t)*(w (V i)*inv k x (V i))| ≤ B*w (V i) := by
    rw [mul_left_comm (r x-s x),mul_left_comm (r t-s t),← mul_sub,abs_mul,
      abs_of_nonneg (h.unit _ (hv i)).1,mul_comm B]
    exact mul_le_mul_of_nonneg_left (compare_one ν h hk hx ht (hv i) hy hv) (h.unit _ (hv i)).1
  have hh := avg_abs ν he
  rw [avg_sub,Probe.scale,Probe.scale,Probe.scale] at hh
  change |(r x-s x)*s t - (r t-s t)*s x| ≤ _ at hh
  rw [show (r x-s x)*s t - (r t-s t)*s x = r x*s t-r t*s x by ring] at hh
  exact hh
end Response.ER.Reverse

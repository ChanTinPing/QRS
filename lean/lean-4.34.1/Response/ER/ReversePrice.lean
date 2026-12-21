module

public import Response.ER.CrossTilt
@[expose] public section
open Real
noncomputable section
namespace Response.ER.Reverse
open Probe (avg)
variable {I J : Type} [Fintype I] [Fintype J] (μ : Probe.Law I) (ν : Probe.Law J)
variable {k : ℕ} {X : I → ℝ} {Y V : J → ℝ} {w : ℝ → ℝ}

theorem stability (h : Weight w) (hk : 2 ≤ k)
    (hx : ∀ i, X i ∈ Set.Icc (0:ℝ) 1)
    (hy : ∀ j, Y j ∈ Set.Icc (0:ℝ) 1) (hv : ∀ j, V j ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < avg ν (fun j => w (V j))) :
    distance μ (fun i => tilt ν k w Y (X i)) (fun i => tilt ν k w V (X i)) ≤
      88 * avg μ (fun i => avg μ (fun j => |X i-X j|)) * avg ν (fun j => |Y j-V j|) := by
  have hm : avg ν (fun j => w (V j)) ≤ avg μ (fun i => tilt ν k w V (X i)) := by
    apply le_trans (Probe.avg_const μ _).ge
    apply Probe.mono
    intro i
    apply Probe.mono
    intro j
    exact le_mul_of_one_le_right (h.unit _ (hv j)).1 (bound hk (hx i) (hv j)).1
  let G i j := 88 * |X i-X j| * avg ν (fun r => |Y r-V r|)
  have he (i j : I) := (compare_both ν h hk (hx i) (hx j) hy hv).trans
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ G i j from mul_nonneg
      (by positivity) (Probe.nonneg ν (fun _ => abs_nonneg _))))
  apply (priced μ (hp.trans_le hm) G he).trans_eq
  simp only [G,avg_right,Probe.scale]
end Response.ER.Reverse

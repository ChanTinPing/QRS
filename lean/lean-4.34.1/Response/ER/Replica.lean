module

public import Response.ER.Pinning
@[expose] public section
open Finset
noncomputable section
namespace Response.ER.Pins
open Probe (avg)
variable {W I : Type} [Fintype W] [Fintype I]
variable (μ : Probe.Law I) (p : Probe.Law W)

def pair (f g : Query W) := avg p (fun w => f.bit w*g.bit w)

theorem pair_mem (f g : Query W) : 0 ≤ pair p f g ∧ pair p f g ≤ 1 :=
  ⟨Probe.nonneg p fun w => mul_nonneg (f.nn w) (g.nn w),
    (Probe.mono p (g := fun _ => 1) (fun w => (mul_le_of_le_one_left (g.nn w) (f.le w)).trans (g.le w))).trans_eq
      (Probe.avg_const _ _)⟩

theorem avg_mul (f g : W → ℝ) : avg p f * avg p g =
    avg p (fun v => avg p (fun w => f v*g w)) := by
  unfold avg
  rw [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def overlap (x y : I → Query W) (v w : W) :=
  avg μ (fun i => (x i).bit v * (y i).bit w)
def center (x y : I → Query W) :=
  avg μ (fun i => prob p (x i) * prob p (y i))

variable (x y : I → Query W)
theorem rep {f : I → W → ℝ} {g : I → W → ℝ} :
    avg p (fun v => avg p (fun w => avg μ (fun i => f i v * g i w))) =
      avg μ (fun i => avg p (f i) * avg p (g i)) := by
  simp_rw [Probe.swap p μ]
  simp only [avg_mul p]

theorem overlap_mean :
    avg p (fun v => avg p (fun w => overlap μ x y v w)) = center μ p x y :=
  rep μ p (f := fun i => (x i).bit) (g := fun i => (y i).bit)

theorem overlap_second :
    avg p (fun v => avg p (fun w => overlap μ x y v w ^ 2)) =
    avg μ (fun i => avg μ (fun j => pair p (x i) (x j) * pair p (y i) (y j))) := by
  simp only [overlap,sq,avg_mul μ]
  simp_rw [Probe.swap p μ]
  unfold pair
  simp only [avg_mul p]
  apply congrArg (avg μ)
  funext i
  apply congrArg (avg μ)
  funext j
  apply congrArg (avg p)
  funext v
  apply congrArg (avg p)
  funext w
  ring
end Response.ER.Pins

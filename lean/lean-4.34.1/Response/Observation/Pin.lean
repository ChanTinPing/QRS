module

public import Response.ER.Iid
public import Response.ER.ReplicaVariance
@[expose] public section
open Finset Response.ER
noncomputable section
namespace Response.Observation
open ER.Pins
open ER.Probe (avg)
variable {W I : Type} [Fintype W] [Fintype I]

theorem avg_sub (p : Probe.Law W) (f g : W → ℝ) :
    avg p (fun w => f w-g w) = avg p f - avg p g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem sq_mean (p : Probe.Law W) (f : W → ℝ) :
    avg p f ^ 2 ≤ avg p (fun w => f w ^ 2) := by
  have h := Probe.mono p (f := fun w => (2*avg p f)*f w)
    (g := fun w => f w ^ 2 + avg p f ^ 2)
    (fun w => by nlinarith [sq_nonneg (avg p f - f w)])
  rw [Probe.scale,Probe.add,Probe.avg_const] at h
  nlinarith

variable (μ : Probe.Law I) (p : Probe.Law W) (x : I → Query W)

def residual (f : Query W) (w : W) := f.bit w - prob p f
def kernel (v w : W) := avg μ (fun i => residual p (x i) v * residual p (x i) w)

theorem res_cov (f g : Query W) :
    avg p (fun w => residual p f w * g.bit w) = cov p f g := by
  simp only [residual,sub_mul,avg_sub,Probe.scale,cov,prob]

theorem res_pair (f g : Query W) :
    avg p (fun w => residual p f w * residual p g w) = cov p f g := by
  simp only [residual,sub_mul,mul_sub,avg_sub,Probe.scale,Probe.scale_right,
    Probe.avg_const,cov,prob]
  ring

theorem square_identity :
    avg p (fun v => avg p (fun w => kernel μ p x v w ^ 2)) = cost μ x p := by
  simp only [kernel,sq,avg_mul μ]
  simp_rw [Probe.swap p μ]
  unfold cost
  simp only [sq,← res_pair,avg_mul p]
  apply congrArg (avg μ)
  funext i
  apply congrArg (avg μ)
  funext j
  apply congrArg (avg p)
  funext v
  apply congrArg (avg p)
  funext w
  ring

theorem linear_identity (g : Query W) :
    avg p (fun v => avg p (fun w => g.bit v * g.bit w * kernel μ p x v w)) =
      avg μ (fun i => cov p (x i) g ^ 2) := by
  simp only [kernel,← Probe.scale μ]
  simp_rw [Probe.swap p μ]
  simp only [sq,← res_cov,avg_mul p]
  apply congrArg (avg μ)
  funext i
  apply congrArg (avg p)
  funext v
  apply congrArg (avg p)
  funext w
  ring

theorem decorrelate (g : Query W) :
    avg μ (fun i => |cov p (x i) g|) ^ 4 ≤ cost μ x p := by
  have ha := sq_mean μ (fun i => |cov p (x i) g|)
  simp only [sq_abs] at ha
  rw [show 4 = 2*2 by decide,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) ha 2).trans
  rw [← linear_identity,← square_identity]
  apply (sq_mean p _).trans
  apply Probe.mono
  intro v
  apply (sq_mean p _).trans
  apply Probe.mono
  intro w
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  exact pow_le_one₀ (mul_nonneg (g.nn _) (g.nn _))
    ((mul_le_of_le_one_left (g.nn w) (g.le v)).trans (g.le w))
end Response.Observation

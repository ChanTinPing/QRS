module

public import Response.ER.ProbeLaw
@[expose] public section
open Finset
noncomputable section
namespace Response.ER.Pins
open Probe (avg)
variable {W : Type} [Fintype W]
structure Query (W : Type) where
  bit : W → ℝ
  nn : ∀ w, 0 ≤ bit w
  le : ∀ w, bit w ≤ 1

variable (p : Probe.Law W) (f : Query W)

def flip : Query W := ⟨fun w => 1-f.bit w,fun w => sub_nonneg.mpr (f.le w),
  fun w => sub_le_self _ (f.nn w)⟩
def prob := avg p f.bit

theorem mem : 0 ≤ prob p f ∧ prob p f ≤ 1 :=
  ⟨Probe.nonneg p f.nn,(Probe.mono p (g := fun _ => 1) f.le).trans_eq (Probe.avg_const _ _)⟩

theorem opposite : prob p (flip f) = 1 - prob p f := by
  unfold prob avg
  simp only [flip,mul_sub,mul_one,sum_sub_distrib,p.total]

def after : Probe.Law W :=
  if h : 0 < prob p f then
    { w := fun w => (p.w w * f.bit w)*(prob p f)⁻¹
      nonneg := fun w => mul_nonneg (mul_nonneg (p.nonneg w) (f.nn w)) (inv_nonneg.mpr h.le)
      total := by rw [← sum_mul]; exact mul_inv_cancel₀ h.ne' }
  else p

theorem bayes (g : W → ℝ) :
    prob p f * avg (after p f) g = avg p (fun w => f.bit w * g w) := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  unfold after
  split
  · rename_i h
    dsimp
    field_simp
  rename_i h
  have hz := le_antisymm (le_of_not_gt h) (mem p f).1
  have he : p.w w * f.bit w = 0 := le_antisymm
    ((single_le_sum (s := univ) (f := fun i => p.w i*f.bit i)
      (fun i _ => mul_nonneg (p.nonneg i) (f.nn i)) (mem_univ w)).trans hz.le)
    (mul_nonneg (p.nonneg w) (f.nn w))
  rw [hz,zero_mul,← mul_assoc,he,zero_mul]

def observe (F : Probe.Law W → ℝ) :=
  prob p f * F (after p f) + prob p (flip f) * F (after p (flip f))

theorem restore (g : W → ℝ) : observe p f (fun q => avg q g) = avg p g := by
  rw [observe,bayes,bayes,← Probe.add]
  congr 1
  funext w
  simp only [flip]
  ring

def cov (g : Query W) := avg p (fun w => f.bit w * g.bit w) - prob p f * prob p g

theorem gain (g : Query W) :
    cov p f g ^ 2 ≤ observe p f (fun q => prob q g ^ 2) - prob p g ^ 2 := by
  have he : observe p f (fun q => (prob q g - prob p g)^2) =
      observe p f (fun q => prob q g ^ 2) - prob p g ^ 2 := by
    have ht : observe p f (fun q => prob q g) = prob p g := restore p f _
    unfold observe at *
    rw [opposite] at *
    linarith [congrArg (fun t => t*prob p g) ht]
  rw [← he,observe,cov,← bayes]
  change (prob p f * prob (after p f) g - _ )^2 ≤ _
  rw [← mul_sub,mul_pow]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (mem p (flip f)).1 (sq_nonneg _))
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (mem p f).1 (mem p f).2 (by decide))
    (sq_nonneg _)
end Response.ER.Pins

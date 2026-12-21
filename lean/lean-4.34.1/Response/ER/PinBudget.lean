module

public import Response.ER.Pinning
@[expose] public section
open Finset
noncomputable section
namespace Response.ER.Pins
open Probe (avg)
variable {W I : Type} [Fintype W] [Fintype I]
variable (μ : Probe.Law I) (x : I → Query W)

def energy (p : Probe.Law W) := avg μ (fun i => prob p (x i)^2)
def cost (p : Probe.Law W) := avg μ (fun i => avg μ (fun j => cov p (x i) (x j)^2))
def draw (F : Probe.Law W → ℝ) (p : Probe.Law W) :=
  avg μ (fun i => observe p (x i) F)

theorem next_mono {F G : Probe.Law W → ℝ} (h : ∀ p, F p ≤ G p) (p : Probe.Law W) :
    draw μ x F p ≤ draw μ x G p := by
  apply Probe.mono
  intro i
  exact add_le_add (mul_le_mul_of_nonneg_left (h _) (mem _ _).1)
    (mul_le_mul_of_nonneg_left (h _) (mem _ _).1)

theorem next_one (p : Probe.Law W) : draw μ x (fun _ => 1) p = 1 := by
  simp [draw,observe,opposite]

theorem next_add (F G : Probe.Law W → ℝ) (p : Probe.Law W) :
    draw μ x (fun q => F q + G q) p = draw μ x F p + draw μ x G p := by
  unfold draw
  rw [← Probe.add]
  apply congrArg (avg μ)
  funext
  unfold observe
  ring

theorem increase (p : Probe.Law W) :
    cost μ x p + energy μ x p ≤ draw μ x (energy μ x) p := by
  unfold cost draw
  have he (i : I) : avg μ (fun j => cov p (x i) (x j)^2) + energy μ x p ≤
      observe p (x i) (energy μ x) := by
    unfold energy observe
    rw [← Probe.add,← Probe.scale,← Probe.scale,← Probe.add]
    apply Probe.mono
    intro j
    exact le_sub_iff_add_le.mp (gain p (x i) (x j))
  have hs := Probe.mono μ he
  rwa [Probe.add,Probe.avg_const] at hs

def bill : ℕ → Probe.Law W → ℝ
  | 0, _ => 0
  | n+1, p => cost μ x p + draw μ x (bill n) p

theorem budget (n : ℕ) (p : Probe.Law W) : bill μ x n p + energy μ x p ≤ 1 := by
  induction n generalizing p with
  | zero =>
    rw [bill,zero_add]
    apply le_trans _ (Probe.avg_const μ 1).le
    exact Probe.mono μ fun i => pow_le_one₀ (mem _ _).1 (mem _ _).2
  | succ n ih =>
    have he := next_mono μ x (F := fun q => bill μ x n q + energy μ x q)
      (G := fun _ => 1) ih p
    rw [next_one,next_add] at he
    rw [bill]
    linarith [increase μ x p]
end Response.ER.Pins

module

public import ERRequestPalm
public import ERRequestReserve
public import ERPoolPath
@[expose] public section

/-! The public degree, private stars and matching requests now specify
the entire repair experiment. The remaining analytic tasks concern
one-star consistency, open paths and the cost of the late rows. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k : ℕ} [NeZero k] {C : ℕ → Type} [∀ l, Fintype (C l)]
    (hd : 0 < d) (rev : ∀ l, C l → C l) (P : ∀ l, Stars l (C l) k)

def reports (l i : ℕ) :=
  sampled (tapes (P l)) (marginal hd (P l)) (rev l) (hiddenPairs l i)

theorem repair_of_stars (hr : ∀ l, Function.Involutive (rev l))
    (send : ∀ l, C l → Option (Fin k))
    (valid : ∀ᶠ l in atTop, starRules (rev l) (send l) (P l))
    (sym : ∀ᶠ l in atTop, ∀ b, supply hd (P l) (rev l b) = supply hd (P l) b)
    (paths : PathDecay hd rev P)
    (budget : Late hd hiddenPairs (reports hd rev P) earlyPairs) :
    RawRepair k d := by
  let κ := fun l => tapes (P l)
  let μ := fun l => marginal hd (P l)
  have fail := rare hd κ μ rev hiddenPairs hr
    (sym.mono fun l h => marginal_balanced hd (P l) (rev l) (hr l) h) (physical_cushion hd)
  have lo : (1/2:ℝ) ≤ 19/20 := by norm_num
  have hi : (19/20:ℝ) < 1 := by norm_num
  have reserve : ∀ᶠ l in atTop, ∀ᶠ i in atTop, (hiddenPairs l i:ℝ) ≤ (host i:ℝ)^(19/20:ℝ) :=
    Eventually.of_forall fun l => Eventually.of_forall fun i =>
      (Nat.cast_le.mpr (window_sizes l i).1).trans (window_sizes l i).2
  exact raw_late hd hiddenPairs (reports hd rev P) (experiment κ μ rev hiddenPairs d)
    earlyPairs lo hi (Eventually.of_forall fun l => Eventually.of_forall (window_sizes l))
    (fun l i z => project_experiment κ μ rev hiddenPairs l i z) budget
    (decay_of_stars hd hiddenPairs rev P (requests μ hiddenPairs d) (shuffles rev hiddenPairs d)
      hr lo hi reserve send valid sym fail paths)

#print axioms repair_of_stars
end Response.ERLower.Macro

module

public import FVTerminal
@[expose] public section

/-!
# Why atoms can obstruct uniformity over priors

For two spins a prior may cancel the interaction exactly on a prescribed
atom. This works for *every* law with an atom when arbitrary deterministic
temperature-dependent priors are allowed.
-/

namespace FVTerminal
noncomputable section
open MeasureTheory SpinChain Real FiniteField

private def cancel (β a : ℝ) (s : Spin 2) := exp (-(β * a * bond s (0,1)))

private def invert : Equiv.Perm (Spin 2) :=
  let f := fun (s : Spin 2) (i : Fin 2) => if i = 0 then !(s i) else s i
  have hf : Function.Involutive f := by
    intro s
    funext i
    unfold f
    split <;> simp_all
  ⟨f,f,hf,hf⟩

private theorem inverted (s : Spin 2) : bond (invert s) (0,1) = - bond s (0,1) := by
  have h {k : ℕ} (x : Spin k) (i : Fin k) : SpinChain.sign x i =
      if x i then 1 else -1 := by rw [SpinChain.sign, dite_eq_left i.isLt]
  rw [bond, bond, h, h, h, h]
  simp only [invert, Equiv.coe_fn_mk]
  cases hx : s 0 <;> simp <;> split <;> norm_num

private theorem zero_corr (β a σ : ℝ) (per : Bool) (g : Draw 2) (hg : g (0,1) = a) :
    corr per β σ (cancel β a) (0,1) g = 0 := by
  have hr (s : Spin 2) : Covariance.ray (cancel β a) (energy per σ g) β s = 1 := by
    have he : (Finset.univ.filter (fun e : Edge 2 => e.1 < e.2)) =
        ({(0,1)} : Finset (Edge 2)) := by decide
    have hd : dist per ((0,1) : Edge 2) = 1 := by cases per <;> decide
    rw [Covariance.ray, cancel, energy, he, Finset.sum_singleton, hg, hd, Nat.cast_one,
      Real.one_rpow, ← exp_add, bond]
    rw [show -(β * a * (SpinChain.sign s ((0:Fin 2).val) * SpinChain.sign s ((1:Fin 2).val))) +
      β * (1 * a * SpinChain.sign s ((0:Fin 2).val) * SpinChain.sign s ((1:Fin 2).val)) = 0 by ring,
      exp_zero]
  have hh (s : Spin 2) : gibbs per β σ (cancel β a) g (invert s) =
      gibbs per β σ (cancel β a) g s := by simp only [gibbs, Covariance.law, hr]
  let f := fun s => gibbs per β σ (cancel β a) g s * bond s (0,1)
  have he : ∑ s, f s = -(∑ s, f s) := by
    refine (Equiv.sum_comp invert f).symm.trans ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold f
    rw [hh, inverted, mul_neg]
  change ∑ s, f s = 0
  linarith

theorem atom_obstruction (ν : Measure ℝ) [IsProbabilityMeasure ν] (β σ a : ℝ) (per : Bool) :
    ∃ p : Spin 2 → ℝ, (∀ x, 0 < p x) ∧
      ν.real {a} / 2 ≤ 1 - (∫ g, pair (Covariance.law p (energy per σ g) β)
        (fun w => overlap w ^ 2) ∂Measure.pi (fun _ : Edge 2 => ν)) := by
  let p := cancel β a
  have hp : ∀ x, 0 < p x := fun _ => exp_pos _
  have hp' := fun x => (hp x).le
  have hn := (Finset.sum_pos (s := Finset.univ) (fun x _ => hp x) Finset.univ_nonempty).ne'
  refine ⟨p,hp,?_⟩
  have h := identity (ν := ν) (per := per) (β := β) (σ := σ) hp' hn (by decide : 0+2 ≤ 2)
  have he : upper 2 = {(0,1)} := by decide
  have hi : embed (offset (by decide : 0+2 ≤ 2)) (0,1) = (0,1) := by decide
  rw [he, Finset.sum_singleton, hi, Nat.cast_ofNat] at h
  let T := {g : Draw 2 | g (0,1) = a}
  let P := iid ν (Edge 2)
  have ht : MeasurableSet T := measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hu : P.real T = ν.real {a} := by
    have hm := measurePreserving_eval (fun _ : Edge 2 => ν) (0,1)
    exact congrArg ENNReal.toReal (hm.measure_preimage (measurableSet_singleton a).nullMeasurableSet)
  have hl : P.real T ≤ ∫ g, loss per β σ p (0,1) g ∂P := by
    rw [← setIntegral_one_eq_measureReal, ← integral_indicator ht]
    refine integral_mono ((integrable_const _).indicator ht) (loss_int hp' hn _) fun g => ?_
    by_cases hg : g ∈ T
    · rw [Set.indicator_of_mem hg, loss, zero_corr β a σ per g hg]
      norm_num
    · rw [Set.indicator_of_notMem hg]
      exact (loss_range hp' hn _ _).1
  rw [hu] at hl
  change ν.real {a} / 2 ≤ 1 - (∫ g, rawSq per β σ p 0 2 g ∂P)
  unfold P at *
  linarith

end
end FVTerminal

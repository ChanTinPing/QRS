module

public import MetastateTiltCore
public import MetastateSpec
@[expose] public section

/-! # Exact covariance of the finite-volume laws

The starting index for a finite set of resampled bonds depends only on
the set and exhaustion. The law holds at every disorder array with the
specified exterior-field version. No exceptional set is needed.
-/

namespace FVGibbs.Metastate
open MeasureTheory Filter FVExterior BoundaryGap SpinReweight
open InfiniteExterior (Ω)
noncomputable section

variable (β σ : ℝ) (F : Finset Key) (ω s : Ω) {j : Selection}

theorem T_asym (p : State) : T β σ F ω s p ∈ Asym ↔ p ∈ Asym := by
  change reverse (T β σ F ω s p) ≠ T β σ F ω s p ↔ reverse p ≠ p
  rw [← T_reverse]
  exact not_congr (Function.LeftInverse.injective (T_inverse β σ F ω s)).eq_iff

theorem T_resample (p : State) :
    T β σ F ω (resample F ω s) p = T β σ F ω s p := by
  have h : potential β σ F ω (resample F ω s) = potential β σ F ω s := by
    funext x
    unfold potential
    refine Finset.sum_congr rfl fun e he => ?_
    rw [show resample F ω s e = s e from ite_eq_left he]
  apply ProbabilityMeasure.toMeasure_injective
  change (p : Measure Config).tilted (potential β σ F ω (resample F ω s)) =
    (p : Measure Config).tilted (potential β σ F ω s)
  rw [h]

theorem T_compose (u : Ω) (p : State) :
    T β σ F s u (T β σ F ω s p) = T β σ F ω u p := by
  have h : potential β σ F ω s + potential β σ F s u = potential β σ F ω u := by
    funext x
    rw [Pi.add_apply, potential, potential, potential, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by unfold BoundaryTail.shift; split <;> ring
  apply ProbabilityMeasure.toMeasure_injective
  change ((p : Measure Config).tilted (potential β σ F ω s)).tilted (potential β σ F s u) =
    (p : Measure Config).tilted (potential β σ F ω u)
  rw [tilted_tilted (weight_integrable β σ F ω s p), h]

theorem T_singleton_plus {n : ℕ} {e : Key}
    (hi : e.1 ∈ block j n) (hk : e.2 ∈ block j n) :
    T β σ {e} ω s (plus β σ j n ω) = plus β σ j n (Function.update ω e (s e)) := by
  apply code_injective
  funext w
  rw [code_singleton]
  apply Eq.symm
  apply (eq_div_iff (denominator _ _ _).ne').mpr
  simp only [code_plus, FVChaos.mean]
  have h := field_update (L := size n) (e := e) hi.1 hk.2 σ ω (s e)
  exact moment_reweight h (BoundaryTail.energy_change hi hk β σ ω (s e)) w 1

private theorem singleton_after {e : Key} (he : e ∉ F) (p : State) :
    T β σ {e} ω s p = T β σ {e} (resample F ω s) s p := by
  have h : potential β σ {e} ω s = potential β σ {e} (resample F ω s) s := by
    funext x
    simp only [potential, Finset.sum_singleton, BoundaryTail.shift, resample, ite_eq_right he]
  apply ProbabilityMeasure.toMeasure_injective
  change (p : Measure Config).tilted (potential β σ {e} ω s) =
    (p : Measure Config).tilted (potential β σ {e} (resample F ω s) s)
  rw [h]

/-- Every bond in F must be internal, including the harmless padded indices. -/
theorem T_plus {n : ℕ} (h : ∀ e ∈ F, e.1 ∈ block j n ∧ e.2 ∈ block j n) :
    T β σ F ω s (plus β σ j n ω) = plus β σ j n (resample F ω s) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [T_empty, show resample ∅ ω s = ω by ext; simp [resample]]
  | @insert e F he ih =>
    obtain ⟨h₁,h₂⟩ := h e (Finset.mem_insert_self _ _)
    have hf (d : Key) (hd : d ∈ F) := h d (Finset.mem_insert_of_mem hd)
    have hup : Function.update (resample F ω s) e (s e) = resample (insert e F) ω s := by
      funext d
      by_cases hd : d = e
      · subst d
        simp [resample]
      · rw [Function.update_of_ne hd]
        simp [resample,hd]
    rw [T_insert β σ F ω s he, ih hf, singleton_after β σ F ω s he,
      T_singleton_plus β σ (resample F ω s) s h₁ h₂, hup]

theorem T_plus_eventually (hj : Middle j) :
    ∀ᶠ n in atTop, ∀ ω s, T β σ F ω s (plus β σ j n ω) =
      plus β σ j n (resample F ω s) := by
  have h : ∀ᶠ n in atTop, ∀ e ∈ F, e.1 ∈ block j n ∧ e.2 ∈ block j n :=
    (eventually_all_finset F).mpr fun e _ =>
      (eventually_atTop.mpr (exhaust hj e.1)).and (eventually_atTop.mpr (exhaust hj e.2))
  exact h.mono fun _ hn ω s => T_plus β σ F ω s hn

theorem act (hj : Middle j) : Act β σ j (T β σ) where
  cont := continuous_T β σ
  law := fun G => T_plus_eventually β σ G hj
  asym := T_asym β σ

end
end FVGibbs.Metastate

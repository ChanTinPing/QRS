module

public import FVDLRRatio
@[expose] public section

/-!
# Transport between arbitrary patterns in a finite region

The intermediate test uses a reciprocal rate and may be unbounded.
Balance.meas is an equality from measure invariance and needs only
measurability. We sum the resulting identities only after inserting
both kernel factors so that the reciprocal weights have disappeared.
-/

namespace FVGibbs
open MeasureTheory Filter
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable {Λ : Finset ℤ} {β σ : ℝ} {ω : Ω} {p : State}

private theorem connected (F : Pattern Λ → ℝ) (step : ∀ u a, F u = F (changeBit a u))
    (u v : Pattern Λ) : F u = F v := by
  suffices h : ∀ T : Finset Λ, ∀ w : Pattern Λ, (∀ j ∉ T, w j = v j) → F w = F v from
    h Finset.univ u (by simp)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro w hw
    rw [show w = v from funext fun j => hw j (by simp)]
  | @insert a T _ ih =>
    intro w hw
    by_cases ha : w a = v a
    · apply ih
      intro j hj
      by_cases h : j = a
      · exact h.symm ▸ ha
      · exact hw j (by simp [h,hj])
    · rw [step w a]
      apply ih
      intro j hj
      by_cases h : j = a
      · subst j
        simp only [changeBit, Function.update_self]
        cases e : w a <;> cases d : v a <;> simp_all
      · simpa only [changeBit, Function.update_of_ne h] using hw j (by simp [h,hj])

private theorem transport (hf : Fields β σ ω p) (hb : ∀ i, Balance β σ ω p i)
    {g : Config → ℝ} (hg : Outside Λ g) (hm : Measurable g)
    (u v : Pattern Λ) :
    (∫ s, if restrictSpin Λ s = u then g s / gamma β σ ω Λ s u else 0 ∂(p : Measure Config)) =
      ∫ s, if restrictSpin Λ s = v then g s / gamma β σ ω Λ s v else 0 ∂(p : Measure Config) := by
  let F (w : Pattern Λ) :=
    ∫ s, if restrictSpin Λ s = w then g s / gamma β σ ω Λ s w else 0 ∂(p : Measure Config)
  refine connected F ?_ u v
  intro w a
  let f (s : Config) := if restrictSpin Λ s = w then
    g s / (gamma β σ ω Λ s w * c β σ ω a s) else 0
  have hm' : Measurable f := Measurable.ite (restrict_event Λ w)
    (hm.div ((gamma_meas β σ ω Λ w).mul (measurable_c β σ ω a))) measurable_const
  refine Eq.trans ?_ (((hb a).meas hm').trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only [f]
    split
    · rw [← div_div, div_mul_cancel₀ _ (c_pos _ _ _ _ _).ne']
    · rw [zero_mul]
  · apply integral_congr_ae
    filter_upwards [hf] with s hs
    dsimp only [f]
    have ht : restrictSpin Λ (toggle a s) = w ↔ restrictSpin Λ s = changeBit a w := by
      rw [restrict_toggle]
      exact ⟨fun h => (change_twice a _).symm.trans (congrArg (changeBit a) h),
        fun h => (congrArg (changeBit a) h).trans (change_twice a _)⟩
    by_cases he : restrictSpin Λ (toggle a s) = w
    · rw [ite_eq_left he, ite_eq_left (ht.mp he), hg.toggle_eq a,
        (gamma_outside β σ ω Λ w).toggle_eq a]
      have hr := gamma_rate β σ ω a s (hs a)
      rw [he, ht.mp he] at hr
      rw [hr, ← div_div, div_mul_cancel₀ _ (c_pos _ _ _ _ _).ne']
    · rw [ite_eq_right he, ite_eq_right (mt ht.mpr he), zero_mul]

theorem cross_patterns (hf : Fields β σ ω p) (hb : ∀ i, Balance β σ ω p i)
    {g : Config → ℝ} (hg : Outside Λ g) (hm : Measurable g)
    (u v : Pattern Λ) :
    (∫ s, if restrictSpin Λ s = u then g s * gamma β σ ω Λ s v else 0 ∂(p : Measure Config)) =
      ∫ s, if restrictSpin Λ s = v then g s * gamma β σ ω Λ s u else 0 ∂(p : Measure Config) := by
  let h (s : Config) := g s * gamma β σ ω Λ s u * gamma β σ ω Λ s v
  have hh : Outside Λ h := by
    intro s t ht
    unfold h
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hg s t ht)
      (gamma_outside β σ ω Λ u s t ht)) (gamma_outside β σ ω Λ v s t ht)
  have hmh : Measurable h :=
    (hm.mul (gamma_meas β σ ω Λ u)).mul (gamma_meas β σ ω Λ v)
  refine Eq.trans ?_ ((transport hf hb hh hmh u v).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only [h]
    rw [mul_right_comm, mul_div_cancel_right₀ _ (gamma_pos _ _ _ _ _ _).ne']
  · refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only [h]
    rw [mul_div_cancel_right₀ _ (gamma_pos _ _ _ _ _ _).ne']

end
end FVGibbs

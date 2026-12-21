module

public import SATEnergyCavityPorts
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


/-- A proper score for a Bernoulli query, including the moment of order zero. -/
def gain : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | n+1, p, a => (n+1:ℝ)*p*a^n-n*a^(n+1)

theorem gain_self (n : ℕ) (p : ℝ) : gain n p p = p^n := by
  cases n <;> simp only [gain] <;> ring

theorem gain_le (n : ℕ) {p a : ℝ} (hp : 0≤p) (ha : 0≤a) :
    gain n p a ≤ p^n := by
  cases n with
  | zero => simp [gain]
  | succ n =>
    induction n with
    | zero => simp [gain]
    | succ n ih =>
      have he : p^(n+1+1)-gain (n+1+1) p a =
          p*(p^(n+1)-gain (n+1) p a)+(n+1:ℝ)*a^n*(p-a)^2 := by
        simp only [gain,Nat.cast_add,Nat.cast_one]
        ring
      rw [← sub_nonneg,he]
      exact add_nonneg (mul_nonneg hp (sub_nonneg.mpr ih)) (by positivity)

theorem gain_bound (n : ℕ) {p a : ℝ} (hp : p ∈ Icc 0 1) (ha : a ∈ Icc 0 1) :
    |gain n p a| ≤ (n:ℝ)+1 := by
  refine abs_le.mpr ⟨?_,(gain_le n hp.1 ha.1).trans
    ((pow_le_one₀ hp.1 hp.2).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))⟩
  cases n with
  | zero => simp [gain]
  | succ n =>
    have h₁ := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) n) (show a^(n+1) ≤ 1 from pow_le_one₀ ha.1 ha.2)
    have h₂ := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) hp.1) (pow_nonneg ha.1 n)
    simp only [gain,Nat.cast_succ]
    linarith only [h₁,h₂]

theorem gain_cont (n : ℕ) : Continuous (fun z : ℝ × ℝ => gain n z.1 z.2) := by
  cases n <;> simp only [gain] <;> fun_prop

theorem gain_linear (n : ℕ) (p a : ℝ) :
    gain n p a = p * gain n 1 a + (1-p) * gain n 0 a := by
  cases n <;> simp only [gain] <;> ring

theorem gain_integrable {Q : Type*} [MeasurableSpace Q] (μ : Measure Q) [IsFiniteMeasure μ]
    (n : ℕ) {p a : Q → UnitInterval} (hp : Measurable p) (ha : Measurable a) :
    Integrable (fun q=> gain n (p q).val (a q).val) μ :=
  (integrable_const ((n:ℝ)+1)).mono'
    ((gain_cont n).measurable.comp (hp.subtypeVal.prodMk ha.subtypeVal)).aestronglyMeasurable
    (.of_forall fun q=>by rw [Real.norm_eq_abs]; exact gain_bound n (p q).property (a q).property)

#print axioms gain_le
#print axioms gain_integrable
end Response.SATModel.ReverseReport.Cavity

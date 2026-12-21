module

public import TrueFourCycleForwardTrueLowSquare
public import TrueFourCycleActualEverDiscrepancy
@[expose] public section

/-! Convert the calculated genuine low-excess pair mass into a
second-moment bound with one explicit high-event remainder. No
measurability of a witness-selector is required: its finite pair
events can be enlarged to equal-outer-mass measurable sets. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem integrate_square_via_outer_pair_events
    {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
    (ν : Measure X) [IsFiniteMeasure ν] (R : X→Finset I)
    (bad : Set X) (f : X→ℝ) (hf : Measurable f)
    (M : ℝ)
    (hGlobal : ∀ x,|f x|≤M)
    (hLocal : ∀ x∉bad,|f x|≤(R x).card) :
    (∫ x,(f x)^2 ∂ν) ≤
      (∑ p : I×I,(ν {x | x∉bad ∧ p.1∈R x ∧ p.2∈R x}).toReal)+M^2*(ν bad).toReal := by
  classical
  let E (p : I×I) : Set X := {x | x∉bad ∧ p.1∈R x ∧ p.2∈R x}
  let cover (p : I×I) := toMeasurable ν (E p)
  let G (p : I×I) := (cover p).indicator (fun _ => (1:ℝ))
  let H := (toMeasurable ν bad).indicator (fun _ => M^2)
  have hP (x : X) : (f x)^2≤(∑ p,G p x)+H x := by
    by_cases hx : x∈bad
    · have hH : H x=M^2 := Set.indicator_of_mem (subset_toMeasurable ν _ hx) _
      have hSq := pow_le_pow_left₀ (abs_nonneg _) (hGlobal x) 2
      rw [sq_abs] at hSq
      rw [hH]
      exact hSq.trans (le_add_of_nonneg_left (Finset.sum_nonneg
        (fun p _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)))
    · let S := (R x) ×ˢ (R x)
      have hR : (f x)^2≤((R x).card:ℝ)^2 := by
        have hr := pow_le_pow_left₀ (abs_nonneg _) (hLocal x hx) 2
        rwa [sq_abs] at hr
      have hG (p : I×I) (hp : p∈S) : G p x=1 := by
        have hE : x∈E p := ⟨hx,(Finset.mem_product.mp hp).1,(Finset.mem_product.mp hp).2⟩
        exact Set.indicator_of_mem (subset_toMeasurable ν (E p) hE) _
      have hSum : ((R x).card:ℝ)^2≤∑ p,G p x := by
        calc
          _ = (S.card:ℝ) := by rw [Finset.card_product,Nat.cast_mul,pow_two]
          _ = ∑ p∈S,G p x := by simp only [Finset.sum_congr rfl (fun p hp => hG p hp),Finset.sum_const,
            _root_.nsmul_eq_mul,mul_one]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun p _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      exact (hR.trans hSum).trans (le_add_of_nonneg_right
        (Set.indicator_nonneg (fun _ _ => sq_nonneg M) _))
  have hfI : Integrable (fun x => (f x)^2) ν := by
    apply integrate_bounded_real ν (hf.pow_const 2) (M^2)
    intro x
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hGlobal x) 2
  have hGI (p : I×I) : Integrable (G p) ν :=
    (integrable_const (1:ℝ)).indicator (measurableSet_toMeasurable _ _)
  have hHI : Integrable H ν :=
    (integrable_const (M^2)).indicator (measurableSet_toMeasurable _ _)
  have hS : Integrable (fun x => ∑ p,G p x) ν := integrable_finset_sum _ (fun p _ => hGI p)
  have hG (p : I×I) : (∫ x,G p x ∂ν)=(ν (E p)).toReal := by
    dsimp only [G]
    rw [integral_indicator (measurableSet_toMeasurable _ _)]
    simp [cover,measure_toMeasurable,Measure.real]
  have hH : (∫ x,H x ∂ν)=M^2*(ν bad).toReal := by
    dsimp only [H]
    rw [integral_indicator (measurableSet_toMeasurable _ _)]
    simp [measure_toMeasurable,Measure.real,mul_comm]
  calc
    _ ≤ ∫ x,(∑ p,G p x)+H x ∂ν := integral_mono hfI (hS.add hHI) hP
    _ = _ := by
      rw [integral_add hS hHI,integral_finset_sum _ (fun p _ => hGI p),hH]
      exact congrArg (· + M^2*(ν bad).toReal) (Finset.sum_congr rfl (fun p _ => hG p))

end
end JSP960.TrueFourCycle

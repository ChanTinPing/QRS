module

public import TrueFourCycleFixedPreplantedJointPayment
public import TrueFourCycleForwardPartialPayment
@[expose] public section

/-! A stop may land between the two lanes of a single paid slot.
Discarding a declared bounded set of such slots pays the floor of the
pair kernel, not a new label or a lost clock-order factorial. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookJointSurvival JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

theorem fixed_ordered_prefix_suffix_with_skips
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (ν : Measure Y) (ρ : Measure Z)
    [SFinite ν] [SFinite ρ]
    {m : ℕ} (old fresh : Finset (Fin m)) (hDis : Disjoint old fresh)
    (D : ℝ) (hD : 0<D) {E : Set ((Fin m→ℝ)×(Y×Z))} (hE : MeasurableSet E)
    (L : (Fin m→ℝ)→Set Y) (R : (Fin m→ℝ)→Set Z)
    (β₀ β₁ : ℝ≥0∞)
    (hOrder : ∀ x : Fin m→ℝ, ¬StrictMono x → Prod.mk x ⁻¹' E=∅)
    (hBox : ∀ x : Fin m→ℝ, ¬(∀ j,x j∈Icc (0:ℝ) 1) → Prod.mk x ⁻¹' E=∅)
    (hCover : ∀ x : Fin m→ℝ, StrictMono x → (∀ j,x j∈Icc (0:ℝ) 1) →
      Prod.mk x ⁻¹' E⊆L x ×ˢ R x)
    (hOld : ∀ x : Fin m→ℝ, StrictMono x → (∀ j,x j∈Icc (0:ℝ) 1) →
      ν (L x)≤β₀ * ∏ j∈old,weightENN D (x j))
    (hNew : ∀ x : Fin m→ℝ, StrictMono x → (∀ j,x j∈Icc (0:ℝ) 1) →
      ρ (R x)≤β₁ * ∏ j∈fresh,weightENN D (x j)) :
    ((Measure.pi (fun _ : Fin m=>clockMeasure)).prod (ν.prod ρ)) E ≤
      (β₀*β₁*(ENNReal.ofReal (1+2*D))^((Finset.univ \ (old∪fresh)).card)) *
        ((ENNReal.ofReal (paidWindowMass D 1))^m * (m.factorial : ℝ≥0∞)⁻¹) := by
  classical
  let skip := Finset.univ \ (old∪fresh)
  let K := ENNReal.ofReal (1+2*D)
  apply true_cut_paid_chain_mass_upper (ν.prod ρ) D hD m hE (β₀*β₁*K^skip.card) hOrder
  intro x hX
  by_cases hU : ∀ j,x j∈Icc (0:ℝ) 1
  · have hPay : (1:ℝ≥0∞)≤K^skip.card * ∏ j∈skip,weightENN D (x j) := by
      rw [←Finset.prod_const,←Finset.prod_mul_distrib]
      simpa only [Finset.prod_const_one] using
        (Finset.prod_le_prod' (s:=skip) (f:=fun _=>(1:ℝ≥0∞))
          (fun j _=>paid_weight_omitted_cost D hD.le (hU j)))
    have hSplit : (∏ j∈skip,weightENN D (x j)) *
        (∏ j∈old,weightENN D (x j)) * (∏ j∈fresh,weightENN D (x j)) =
        ∏ j,weightENN D (x j) := by
      rw [mul_assoc,←Finset.prod_union hDis]
      exact Finset.prod_sdiff (Finset.subset_univ _)
    calc
      _ ≤ (ν.prod ρ) (L x×ˢR x) := measure_mono (hCover x hX hU)
      _ = ν (L x)*ρ (R x) := Measure.prod_prod _ _
      _ ≤ (β₀*(∏ j∈old,weightENN D (x j))) * (β₁*(∏ j∈fresh,weightENN D (x j))) :=
        mul_le_mul' (hOld x hX hU) (hNew x hX hU)
      _ ≤ ((β₀*(∏ j∈old,weightENN D (x j))) * (β₁*(∏ j∈fresh,weightENN D (x j)))) *
        (K^skip.card * ∏ j∈skip,weightENN D (x j)) := by
          simpa only [mul_one] using mul_le_mul_left' hPay
            ((β₀*(∏ j∈old,weightENN D (x j))) * (β₁*(∏ j∈fresh,weightENN D (x j))))
      _ = _ := by rw [←hSplit]; ac_rfl
  · rw [hBox x hU,measure_empty]
    exact zero_le _

end
end JSP960.TrueFourCycle


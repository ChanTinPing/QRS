module

public import TrueFourCycleEffectivePhysicalRatioDyson
public import TrueFourCycleEffectivePhaseOrderedWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section

/-- The positive mixed envelope needs row mass 1+δ, not a crude
degree cap 2. Round the upper row bound *down* before applying the
actual host link degree argument, without losing a term 1/D. -/
theorem effective_proxy_positive_link_near_rows
    {N : ℕ} (g : Graph) (os : Finset Offer) (hw : ∀ a∈os,Eligible g a)
    (hPool : ∀ a,Eligible g a→a∈os)
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (hBound : ∀ e∈g.toFinset,e.2<N)
    {D δ : ℝ} (hD : 0<D) (hδ : 0≤δ)
    (hRows : ∀ e∈g.toFinset,
      |((edgeHitChoices os e).card : ℝ)-D|≤δ*D)
    (u : GraphVertex g) :
    (∀ i,rowAbs (effectivePhysicalLink g u D) i≤1+δ) ∧
    (∀ j,columnAbs (effectivePhysicalLink g u D) j≤1+δ) := by
  let Δ := ⌊(1+δ)*D⌋₊
  have hNon : 0≤(1+δ)*D := by positivity
  have hΔ : ∀ e∈g.toFinset,(edgeHitChoices os e).card≤Δ := by
    intro e he
    exact Nat.le_floor (by linarith only [(abs_le.mp (hRows e he)).2])
  have hVal : (Δ:ℝ)≤(1+δ)*D := Nat.floor_le hNon
  have hCap : (Δ:ℝ)*D⁻¹≤1+δ := by
    calc
      _ ≤ ((1+δ)*D)*D⁻¹ :=
        mul_le_mul_of_nonneg_right hVal (inv_nonneg.mpr hD.le)
      _ = _ := by rw [mul_assoc,mul_inv_cancel₀ hD.ne',mul_one]
  obtain ⟨hRow,hCol⟩:=effective_physical_link_rows g os hw hPool hSort hBound hΔ D hD.le u
  have hPos i j := effective_physical_link_nonneg g u hD.le i j
  exact ⟨fun i=>by
    simpa only [rowAbs,abs_of_nonneg (hPos i _)] using (hRow i).trans hCap,
    fun j=>by
      simpa only [columnAbs,abs_of_nonneg (hPos _ j)] using (hCol j).trans hCap⟩

/-- Exponential summation absorbs the near-unit row inflation once,
not a factor two per word. -/
theorem effective_proxy_positive_row_exponential {δ U V : ℝ}
    (hδ : 0≤δ) (hδ₁ : δ≤1) (hU : 0≤U) (hV : 0≤V)
    (hSmall : 7*δ*(U+V)≤Real.log 2) :
    Real.exp ((1+δ)^3*(U+V))≤2*Real.exp (U+V) := by
  have hSq := mul_le_mul_of_nonneg_right hδ₁ hδ
  have hCub := mul_le_mul_of_nonneg_right hSq hδ
  have hp : (1+δ)^3≤1+7*δ := by nlinarith only [hSq,hCub]
  have h := mul_le_mul_of_nonneg_right hp (add_nonneg hU hV)
  have hPhase : (1+δ)^3*(U+V)≤(U+V)+Real.log 2 := by
    nlinarith only [h,hSmall]
  calc
    _ ≤ Real.exp ((U+V)+Real.log 2) := Real.exp_le_exp.mpr hPhase
    _ = _ := by
      rw [Real.exp_add, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
      ring

#print axioms effective_proxy_positive_link_near_rows
#print axioms effective_proxy_positive_row_exponential
end
end JSP960.TrueFourCycle

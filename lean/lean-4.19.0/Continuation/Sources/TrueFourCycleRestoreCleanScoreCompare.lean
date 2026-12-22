module

public import TrueFourCycleRestorePrivatePortTape
public import TrueFourCycleRestoreTerminalReadout
public import TrueFourCycleRestorePacketCoverage
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open scoped BigOperators Classical
noncomputable section

/-- A zero lifetime used on a missing rim slot is just a deterministic
    Boolean zero at 1. Such missing slots have no borrowed physical mark. -/
def restorePackedRimScore (q : ℝ) (keep : Fin 4→Bool) (life : Fin 4→ℝ)
    (chord t s : ℝ) (leftOn rightOn : Bool) : ℝ :=
  let x (i : Fin 4) := bit (keep i && decide (1<life i))
  let left := leftOn && decide (t<life 0 ∧ t<life 1 ∧ t<chord)
  let right := rightOn && decide (s<life 2 ∧ s<life 3 ∧ s<chord)
  restoreRimTwoIncrement q (x 0) (x 1) (x 2) (x 3) left right (decide (t<s))

theorem restore_packed_score_keeps_missing (q : ℝ) (L : Finset (Fin 4))
    (life : Fin 4→ℝ) (chord t s : ℝ) (onL onR : Bool)
    (hq : q∈Icc (0:ℝ) 1) :
    |restorePackedRimScore q (fun i=>decide (i∈L)) life chord t s onL onR| ≤
      2*q^((Finset.univ\L).card) := by
  let x (i : Fin 4) := bit (decide (i∈L) && decide (1<life i))
  let ℓ := restoreWinsLeft
    (onL && decide (t<life 0 ∧ t<life 1 ∧ t<chord))
    (onR && decide (s<life 2 ∧ s<life 3 ∧ s<chord)) (decide (t<s))
  let r := restoreWinsRight
    (onL && decide (t<life 0 ∧ t<life 1 ∧ t<chord))
    (onR && decide (s<life 2 ∧ s<life 3 ∧ s<chord)) (decide (t<s))
  let y (i : Fin 4) := if (if i.val<2 then ℓ else r) then 0 else x i
  have hx (i : Fin 4) (hi : i∉L) : x i=0 := by simp [x,hi,bit]
  have hy (i : Fin 4) (hi : i∉L) : y i=0 := by simp [y,hx i hi]
  have hxB (i : Fin 4) : x i∈Icc (0:ℝ) 1 := by unfold x bit; split <;> norm_num
  have hyB (i : Fin 4) : y i∈Icc (0:ℝ) 1 := by
    change (if (if i.val<2 then ℓ else r) = true then 0 else x i) ∈ Icc (0:ℝ) 1
    by_cases h : (if i.val<2 then ℓ else r) = true
    · rw [ite_eq_left h]
      exact ⟨le_rfl,zero_le_one⟩
    · rw [ite_eq_right h]
      exact hxB i
  have h := restore_centered_delta_missing_slot L q y x hq hy hx hyB hxB
  have hEq : restorePackedRimScore q (fun i=>decide (i∈L)) life chord t s onL onR =
      (∏ i,(y i-q))-(∏ i,(x i-q)) := by
    change restoreRimTwoScore q (x 0) (x 1) (x 2) (x 3) ℓ r -
      restoreRimTwoScore q (x 0) (x 1) (x 2) (x 3) false false = _
    rw [Fin.prod_univ_four,Fin.prod_univ_four]
    have h0 : (0 : Fin 4).val < 2 := by decide
    have h1 : (1 : Fin 4).val < 2 := by decide
    have h2 : ¬(2 : Fin 4).val < 2 := by decide
    have h3 : ¬(3 : Fin 4).val < 2 := by decide
    have hy3 : y 3 = if r then 0 else x 3 := by
      change (if (if (3 : Fin 4).val<2 then ℓ else r) = true then 0 else x 3) = _
      rw [ite_eq_right h3]
    rw [hy3]
    cases hL : ℓ <;> cases hR : r <;>
      simp [y,hL,hR,restoreRimTwoScore,restoreRimPair] <;> ring
  rwa [hEq]

/-- Compare the coupled scalar reads while retaining all absent-rim
    powers. The ambient law is the full (unconditioned) master tape. -/
theorem restore_integral_error_supported_on_bad {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (B : Set X) (hB : MeasurableSet B)
    (F G : X→ℝ) (hF : Integrable F μ) (hG : Integrable G μ) (C : ℝ)
    (hC : ∀ᵐ x ∂μ, |F x-G x|≤C)
    (hAgree : ∀ᵐ x ∂μ, x∉B → F x=G x) :
    |(∫ x,F x ∂μ)-(∫ x,G x ∂μ)|≤C*(μ B).toReal := by
  rw [←MeasureTheory.integral_sub hF hG]
  refine (abs_integral_le_integral_abs).trans ?_
  have hInt := (hF.sub hG).abs
  have hCard : Integrable (B.indicator (fun _ : X=>C)) μ := (integrable_const C).indicator hB
  have hDom : ∀ᵐ x ∂μ, |F x-G x|≤B.indicator (fun _ : X=>C) x := by
    filter_upwards [hC,hAgree] with x hx hEq
    by_cases hb : x∈B
    · rwa [Set.indicator_of_mem hb]
    · simp only [Set.indicator_of_notMem hb,hEq hb,sub_self,abs_zero,le_refl]
  refine (integral_mono_ae hInt hCard hDom).trans_eq ?_
  rw [MeasureTheory.integral_indicator hB,setIntegral_const,smul_eq_mul,mul_comm,Measure.real]

end
end JSP960.TrueFourCycle

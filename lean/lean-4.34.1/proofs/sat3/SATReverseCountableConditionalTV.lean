module

public import SATReverseGroupAverage
@[expose] public section

/-! For a countable old reverse label, one joint event can read a different
measurable answer event on every label. Thus the supremum over joint events
pays the mean of the *conditional* total variations, not merely a fixed test. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Filter Set MeasureTheory ProbabilityTheory InformationTheory
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A]

def eventValues (P Q : Measure A) : Set ℝ :=
  {x | ∃ s : Set A, MeasurableSet s ∧ x = P.real s - Q.real s}

/-- Usual probability TV. Signed differences suffice by complementation. -/
def jointEventTV (P Q : Measure A) : ℝ := sSup (eventValues P Q)

theorem eventValues_nonempty (P Q : Measure A) : (eventValues P Q).Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, by simp⟩

theorem eventValues_bddAbove (P Q : Measure A) [IsProbabilityMeasure P] :
    BddAbove (eventValues P Q) := by
  refine ⟨1, ?_⟩
  rintro x ⟨s, _, rfl⟩
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans measureReal_le_one

theorem jointEventTV_nonneg (P Q : Measure A) [IsProbabilityMeasure P] :
    0 ≤ jointEventTV P Q := by
  exact le_csSup (eventValues_bddAbove P Q) ⟨∅, MeasurableSet.empty, by simp⟩

theorem jointEventTV_le_one (P Q : Measure A) [IsProbabilityMeasure P] :
    jointEventTV P Q ≤ 1 := by
  apply csSup_le (eventValues_nonempty P Q)
  rintro x ⟨s, _, rfl⟩
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans measureReal_le_one

theorem event_le_jointEventTV (P Q : Measure A) [IsProbabilityMeasure P]
    {s : Set A} (hs : MeasurableSet s) : P.real s-Q.real s≤jointEventTV P Q :=
  le_csSup (eventValues_bddAbove P Q) ⟨s,hs,rfl⟩

theorem jointEventTV_exists_near (P Q : Measure A) {z : ℝ}
    (h : z < jointEventTV P Q) : ∃ s : Set A, MeasurableSet s ∧ z < P.real s - Q.real s := by
  by_contra! hn
  exact h.not_ge (csSup_le (eventValues_nonempty P Q) (fun _ ⟨s,hs,hv⟩ => hv ▸ hn s hs))

theorem jointEventTV_le_group_kl {U B : Type*} [MeasurableSpace U] [MeasurableSpace B]
    (P : Measure (U×B)) [IsProbabilityMeasure P] (q : Measure B) [IsProbabilityMeasure q]
    (h : klDiv P (P.fst.prod q) ≠ ∞) :
    jointEventTV P (P.fst.prod P.snd) ≤ 4 * Real.sqrt (klDiv P (P.fst.prod q)).toReal := by
  apply csSup_le (eventValues_nonempty ..)
  rintro x ⟨s, _, rfl⟩
  have hs := reverse_group_own_average_event_kl P q h s
  have hr : 0 ≤ 4 * Real.sqrt (klDiv P (P.fst.prod q)).toReal := by positivity
  have he : (4 * Real.sqrt (klDiv P (P.fst.prod q)).toReal)^2 =
      16*(klDiv P (P.fst.prod q)).toReal := by
    rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
    norm_num
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) hr).mp (hs.trans_eq he.symm))

private theorem compProd_event_real {U B : Type*} [MeasurableSpace U] [MeasurableSpace B]
    [Countable U] [MeasurableSingletonClass U] (m : Measure U) [IsProbabilityMeasure m]
    (K : Kernel U B) [IsMarkovKernel K] {S : Set (U×B)} (hS : MeasurableSet S) :
    (m ⊗ₘ K).real S = ∫ u, (K u).real (Prod.mk u ⁻¹' S) ∂m := by
  rw [Measure.real,Measure.compProd_apply hS]
  exact (integral_toReal ((measurable_of_countable _).aemeasurable)
    (Eventually.of_forall fun u => measure_lt_top (K u) _)).symm

private theorem bounded_countable_integrable {U : Type*} [MeasurableSpace U]
    [Countable U] [MeasurableSingletonClass U] (m : Measure U) [IsProbabilityMeasure m]
    (f : U→ℝ) (hf0 : ∀ u, 0≤f u) (hf1 : ∀ u, f u≤1) : Integrable f m :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (Eventually.of_forall fun u => by simpa [Real.norm_eq_abs,abs_of_nonneg (hf0 u)] using hf1 u)

theorem mean_conditional_tv_le_joint {U B : Type*} [MeasurableSpace U] [MeasurableSpace B]
    [Countable U] [MeasurableSingletonClass U] (m : Measure U) [IsProbabilityMeasure m]
    (K L : Kernel U B) [IsMarkovKernel K] [IsMarkovKernel L] :
    (∫ u, jointEventTV (K u) (L u) ∂m) ≤ jointEventTV (m ⊗ₘ K) (m ⊗ₘ L) := by
  let t := fun u=>jointEventTV (K u) (L u)
  let a := ∫ u,t u ∂m
  let b := jointEventTV (m ⊗ₘ K) (m ⊗ₘ L)
  change a≤b
  by_contra! hbad
  let δ := (a-b)/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hExists (u : U) := jointEventTV_exists_near (K u) (L u)
    (show t u-δ<jointEventTV (K u) (L u) by simp [t,hδ])
  choose E hEm hEN using hExists
  let S := ⋃ u, ({u} : Set U) ×ˢ E u
  have hS : MeasurableSet S := MeasurableSet.iUnion fun u => (measurableSet_singleton u).prod (hEm u)
  have hs (u : U) : Prod.mk u ⁻¹' S=E u := by
    ext v
    simp [S]
  have hiK : Integrable (fun u => (K u).real (E u)) m :=
    bounded_countable_integrable m _ (fun _=>ENNReal.toReal_nonneg) (fun _=>measureReal_le_one)
  have hiL : Integrable (fun u => (L u).real (E u)) m :=
    bounded_countable_integrable m _ (fun _=>ENNReal.toReal_nonneg) (fun _=>measureReal_le_one)
  have hit : Integrable t m := bounded_countable_integrable m t
    (fun u=>jointEventTV_nonneg (K u) (L u)) (fun u=>jointEventTV_le_one (K u) (L u))
  have hBound :
      (∫ u,(t u-δ) ∂m) ≤ ∫ u,((K u).real (E u)-(L u).real (E u)) ∂m :=
    integral_mono (hit.sub (integrable_const _)) (hiK.sub hiL) (fun u => (hEN u).le)
  rw [integral_sub hit (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_sub hiK hiL] at hBound
  have hAct := event_le_jointEventTV (m ⊗ₘ K) (m ⊗ₘ L) hS
  rw [compProd_event_real m K hS, compProd_event_real m L hS] at hAct
  simp_rw [hs] at hAct
  change a-δ ≤ _ at hBound
  change _ ≤ b at hAct
  have hCross := hBound.trans hAct
  dsimp [δ] at hCross
  linarith

#print axioms jointEventTV_le_group_kl
#print axioms mean_conditional_tv_le_joint
 

theorem abs_event_le_jointEventTV (P Q : Measure A)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set A} (hs : MeasurableSet s) : |P.real s-Q.real s| ≤ jointEventTV P Q := by
  have hSame := event_le_jointEventTV P Q hs
  have hOpp := event_le_jointEventTV P Q hs.compl
  have hP : P.real s + P.real sᶜ = 1 := probReal_add_probReal_compl hs
  have hQ : Q.real s + Q.real sᶜ = 1 := probReal_add_probReal_compl hs
  exact abs_le.mpr ⟨by linarith, hSame⟩

/-- Conditional at one retained starting type. No finite-alphabet assumption on the report. -/
theorem reverse_group_own_average_tv {U B : Type*} [MeasurableSpace U] [MeasurableSpace B]
    [Countable U] [MeasurableSingletonClass U] (m : Measure U) [IsProbabilityMeasure m]
    (K : Kernel U B) [IsMarkovKernel K] (q : Measure B) [IsProbabilityMeasure q]
    (h : klDiv (m ⊗ₘ K) (m.prod q) ≠ ∞) :
    (∫ u, jointEventTV (K u) (K ∘ₘ m) ∂m) ≤
      4 * Real.sqrt (klDiv (m ⊗ₘ K) (m.prod q)).toReal := by
  let P := m ⊗ₘ K
  let avg : Measure B := K ∘ₘ m
  have hP : P.fst = m := Measure.fst_compProd _ _
  have hA : P.snd = avg := Measure.snd_compProd _ _
  have hBill : klDiv P (P.fst.prod q) ≠ ∞ := by rw [hP]; exact h
  have hout := jointEventTV_le_group_kl P q hBill
  rw [hP,hA] at hout
  have hmean := mean_conditional_tv_le_joint m K (Kernel.const U avg)
  rw [Measure.compProd_const] at hmean
  simp only [Kernel.const_apply] at hmean
  exact hmean.trans hout

#print axioms abs_event_le_jointEventTV
#print axioms reverse_group_own_average_tv

end Response.SATModel.ReverseReport

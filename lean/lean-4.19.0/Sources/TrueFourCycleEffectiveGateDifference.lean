module

public import TrueFourCycleEffectiveFirstWinner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section

/-! Signed gate-corner cancellation. A centered score that vanishes
when any requisite gate is removed can be represented as a mixed
difference *before* absolute values. Its samplewise support then
requires a bare-eligible copy of every requisite gate; no independence
between those eligibility events is asserted. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

variable {I : Type*} [DecidableEq I]

def gateDifference (i : I) (f : Finset I → ℝ) (S : Finset I) : ℝ :=
  f (insert i S) - f (S.erase i)

def mixedGateDifference : List I → (Finset I → ℝ) → Finset I → ℝ
  | [], f => f
  | i::rest, f => gateDifference i (mixedGateDifference rest f)

def GateEraseInvariant (i : I) (f : Finset I → ℝ) : Prop :=
  ∀ S, f (S.erase i) = f S

theorem gateDifference_eq_zero_of_invariant (i : I) (f : Finset I → ℝ)
    (h : GateEraseInvariant i f) (S : Finset I) :
    gateDifference i f S = 0 := by
  have hh := h (insert i S)
  rw [Finset.erase_insert_eq_erase] at hh
  unfold gateDifference
  rw [hh,sub_self]

theorem gateDifference_preserves_erase_invariant (i j : I) (f : Finset I → ℝ)
    (h : GateEraseInvariant i f) : GateEraseInvariant i (gateDifference j f) := by
  intro S
  by_cases he : i = j
  · subst j
    rw [gateDifference_eq_zero_of_invariant _ _ h,gateDifference_eq_zero_of_invariant _ _ h]
  · unfold gateDifference
    rw [← Finset.erase_insert_of_ne (Ne.symm he),Finset.erase_right_comm (a := i),h,h]

theorem mixedGateDifference_preserves_invariant (ls : List I) (i : I)
    (f : Finset I → ℝ) (h : GateEraseInvariant i f) :
    GateEraseInvariant i (mixedGateDifference ls f) := by
  induction ls with
  | nil => exact h
  | cons j ls ih => exact gateDifference_preserves_erase_invariant i j _ ih

theorem mixedGateDifference_eq_zero_of_mem_invariant (ls : List I) (i : I)
    (f : Finset I → ℝ) (h : GateEraseInvariant i f) (hi : i ∈ ls) (S : Finset I) :
    mixedGateDifference ls f S = 0 := by
  induction ls generalizing S with
  | nil => simp at hi
  | cons j ls ih =>
    rcases List.mem_cons.mp hi with rfl | hh
    · exact gateDifference_eq_zero_of_invariant _ _
        (mixedGateDifference_preserves_invariant _ _ _ h) _
    · simp only [mixedGateDifference,gateDifference,ih hh,sub_self]

theorem mixedGateDifference_zero_when_gate_absent (ls : List I) (i : I)
    (f : Finset I → ℝ) (h : ∀ S, i ∉ S → f S = 0) (hi : i ∉ ls)
    (S : Finset I) (hs : i ∉ S) : mixedGateDifference ls f S = 0 := by
  induction ls generalizing S with
  | nil => exact h S hs
  | cons j ls ih =>
    have hij : i ≠ j := fun he => hi (he.symm ▸ List.mem_cons_self)
    have hil : i ∉ ls := fun hm => hi (List.mem_cons_of_mem _ hm)
    change mixedGateDifference ls f (insert j S) - mixedGateDifference ls f (S.erase j) = 0
    rw [ih hil _ (by simpa only [Finset.mem_insert,hij,false_or] using hs),
      ih hil _ (fun hm => hs (Finset.mem_of_mem_erase hm)),sub_self]

theorem mixedGateDifference_eq_top_corner (ls : List I) (hN : ls.Nodup)
    (f : Finset I → ℝ) (h : ∀ S, (∃ i ∈ ls, i ∉ S) → f S = 0)
    (S : Finset I) (hDis : Disjoint S ls.toFinset) :
    mixedGateDifference ls f S = f (S ∪ ls.toFinset) := by
  induction ls generalizing S with
  | nil => simp [mixedGateDifference]
  | cons j ls ih =>
    obtain ⟨hj,hNl⟩ := List.nodup_cons.mp hN
    have hLt (T : Finset I) : (∃ i ∈ ls, i ∉ T) → f T = 0 := by
      rintro ⟨i,hi,hT⟩
      exact h T ⟨i,List.mem_cons_of_mem _ hi,hT⟩
    have hNo (T : Finset I) (hT : j ∉ T) : f T = 0 := h T ⟨j,List.mem_cons_self,hT⟩
    have hYes : Disjoint (insert j S) ls.toFinset := by
      apply Finset.disjoint_left.mpr
      intro a ha hl
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hj (List.mem_toFinset.mp hl)
      · exact Finset.disjoint_left.mp hDis ha (List.mem_toFinset.mpr
          (List.mem_cons_of_mem _ (List.mem_toFinset.mp hl)))
    change mixedGateDifference ls f (insert j S) - mixedGateDifference ls f (S.erase j) = _
    rw [ih hNl hLt _ hYes,mixedGateDifference_zero_when_gate_absent _ _ _ hNo hj _
       (Finset.not_mem_erase j S),sub_zero,List.toFinset_cons]
    congr 1
    ext a
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto

theorem abs_mixedGateDifference_le {f : Finset I → ℝ} (h : ∀ S, |f S| ≤ 1)
    (ls : List I) (S : Finset I) : |mixedGateDifference ls f S| ≤ (2:ℝ)^ls.length := by
  induction ls generalizing S with
  | nil => simpa [mixedGateDifference] using h S
  | cons j ls ih =>
    change |mixedGateDifference ls f (insert j S) - mixedGateDifference ls f (S.erase j)| ≤ _
    apply (abs_sub _ _).trans
    calc
      _ ≤ (2:ℝ)^ls.length + (2:ℝ)^ls.length := add_le_add (ih _) (ih _)
      _ = _ := by rw [List.length_cons,pow_succ]; ring

theorem iter_integrable_gateDifference {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → Finset I → ℝ) (hInt : ∀ S, Integrable (fun x => f x S) μ)
    (ls : List I) (S : Finset I) : Integrable (fun x => mixedGateDifference ls (f x) S) μ := by
  induction ls generalizing S with
  | nil => exact hInt S
  | cons j ls ih => exact (ih (insert j S)).sub (ih (S.erase j))

theorem integral_mixedGateDifference {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → Finset I → ℝ) (hInt : ∀ S, Integrable (fun x => f x S) μ)
    (ls : List I) (S : Finset I) :
    (∫ x, mixedGateDifference ls (f x) S ∂μ) =
      mixedGateDifference ls (fun T => ∫ x,f x T ∂μ) S := by
  induction ls generalizing S with
  | nil => rfl
  | cons j ls ih =>
    change (∫ x, mixedGateDifference ls (f x) (insert j S) -
      mixedGateDifference ls (f x) (S.erase j) ∂μ) = _
    rw [integral_sub (iter_integrable_gateDifference μ f hInt ls _)
      (iter_integrable_gateDifference μ f hInt ls _),ih,ih]
    rfl

theorem effective_multiworld_gate_difference_support {Q : Type*}
    (bare : Q → I → Bool) (order : Q → List I) (score : (Q → Option I) → ℝ)
    (ls : List I) (S : Finset I) (i : I) (hi : i ∈ ls)
    (hDead : ∀ q, bare q i = false) :
    mixedGateDifference ls
      (fun E => score (fun q => orderedCoreWinner E (bare q) (order q))) S = 0 := by
  apply mixedGateDifference_eq_zero_of_mem_invariant _ i _ _ hi S
  intro E
  apply congrArg score
  funext q
  have h := orderedCoreWinner_ignore_bare_dead E (bare q) (order q) i (hDead q)
  by_cases hE : i ∈ E
  · simpa only [Finset.insert_eq_of_mem hE] using h.symm
  · rw [Finset.erase_eq_of_not_mem hE]

end
end JSP960.TrueFourCycle


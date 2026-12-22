module

public import TrueFourCycleEffectiveSharedMarkClockProduct
public import TrueFourCycleEffectiveSharedSpokeTwoTimes
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

def effectiveSpokeClockToPath {L k l : ℕ} (h : k+l=L) : Fin k ⊕ Fin l→Fin L
  | .inl i => ⟨i.val,by omega⟩
  | .inr i => (⟨i.val,by omega⟩ : Fin L).rev

def effectivePathClockToSpoke {L k l : ℕ} (h : k+l=L) (i : Fin L) : Fin k ⊕ Fin l :=
  if hi : i.val<k then .inl ⟨i.val,hi⟩ else
    .inr ⟨i.rev.val,by rw [Fin.val_rev]; omega⟩

def effectiveSpokeClockEquiv {L k l : ℕ} (h : k+l=L) : Fin k ⊕ Fin l ≃ Fin L where
  toFun := effectiveSpokeClockToPath h
  invFun := effectivePathClockToSpoke h
  left_inv i := by
    cases i with
    | inl i => simp [effectiveSpokeClockToPath,effectivePathClockToSpoke,i.isLt]
    | inr i =>
      let j : Fin L := ⟨i.val,by omega⟩
      have hj : ¬j.rev.val<k := by rw [Fin.val_rev]; dsimp [j]; omega
      change effectivePathClockToSpoke h j.rev=.inr i
      simp only [effectivePathClockToSpoke,dite_eq_right hj,Fin.rev_rev]
      rfl
  right_inv i := by
    unfold effectivePathClockToSpoke
    split
    · rfl
    · exact Fin.rev_rev i

abbrev EffectiveSpokeClockData (k l : ℕ) := (Fin k→ℝ)×(Fin l→ℝ)

def effectiveSpokeClockData {L k l : ℕ} (h : k+l=L) :
    (Fin L→ℝ) ≃ᵐ EffectiveSpokeClockData k l :=
  effectiveTapeCoordinateSplit (effectiveSpokeClockEquiv h)

theorem effective_spoke_clock_data_preserves {L k l : ℕ} (h : k+l=L)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (effectiveSpokeClockData h) (Measure.pi μ)
      ((Measure.pi fun i : Fin k=>μ (effectiveSpokeClockEquiv h (.inl i))).prod
        (Measure.pi fun i : Fin l=>μ (effectiveSpokeClockEquiv h (.inr i)))) :=
  effectiveTapeCoordinateSplit_preserves (effectiveSpokeClockEquiv h) μ

theorem effective_spoke_clock_data_left {L k l : ℕ} (h : k+l=L) (x : Fin L→ℝ) (i : Fin k) :
    (effectiveSpokeClockData h x).1 i = x ⟨i.val,by omega⟩ := by
  exact effectiveTapeCoordinateSplit_left (effectiveSpokeClockEquiv h) x i

theorem effective_spoke_clock_data_right {L k l : ℕ} (h : k+l=L) (x : Fin L→ℝ) (i : Fin l) :
    (effectiveSpokeClockData h x).2 i = x ((⟨i.val,by omega⟩ : Fin L).rev) := by
  exact effectiveTapeCoordinateSplit_right (effectiveSpokeClockEquiv h) x i

#print axioms effective_spoke_clock_data_preserves
end
end JSP960.TrueFourCycle

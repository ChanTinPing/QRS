module

public import TrueFourCycleRestoreClockCalibrationMean
public import TrueFourCycleRestorePrivateJointMean
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.CodegreeMomentAssembly
open scoped BigOperators Classical
noncomputable section

def restoreLeftPair : Finset (Fin 4) := {0,1}
def restoreRightPair : Finset (Fin 4) := {2,3}

theorem restore_left_gate_mark_event (z : RestorePorts→ℝ) (t : ℝ) :
    restoreReadCuts (restoreGateProbe restoreLeftPair t) z ↔
      restorePrivateLeft (fun i=>z (.inl i)) (z (.inr ())) t := by
  constructor
  · intro h
    exact ⟨by simpa [restoreGateProbe,restoreReadCut,restoreLeftPair] using h (.inl 0),
      by simpa [restoreGateProbe,restoreReadCut,restoreLeftPair] using h (.inl 1),
      by simpa [restoreGateProbe,restoreReadCut] using h (.inr ())⟩
  · rintro ⟨h0,h1,hC⟩ i
    cases i with
    | inl i => fin_cases i <;> simp [restoreGateProbe,restoreReadCut,restoreLeftPair,h0,h1]
    | inr i => cases i; exact hC

theorem restore_right_gate_mark_event (z : RestorePorts→ℝ) (t : ℝ) :
    restoreReadCuts (restoreGateProbe restoreRightPair t) z ↔
      restorePrivateRight (fun i=>z (.inl i)) (z (.inr ())) t := by
  constructor
  · intro h
    exact ⟨by simpa [restoreGateProbe,restoreReadCut,restoreRightPair] using h (.inl 2),
      by simpa [restoreGateProbe,restoreReadCut,restoreRightPair] using h (.inl 3),
      by simpa [restoreGateProbe,restoreReadCut] using h (.inr ())⟩
  · rintro ⟨h2,h3,hC⟩ i
    cases i with
    | inl i => fin_cases i <;> simp [restoreGateProbe,restoreReadCut,restoreRightPair,h2,h3]
    | inr i => cases i; exact hC

theorem restore_gate_read_weight_left_exact (c t : ℝ) (z : RestorePorts→ℝ) :
    let x (i : Fin 4) := restoreRealBit (1<z (.inl i))
    restoreRimLeftIncrement c (x 0) (x 1) (x 2) (x 3)
      (decide (restorePrivateLeft (fun i=>z (.inl i)) (z (.inr ())) t)) =
        restorePhysicalProbeDelta restoreLeftPair c (restoreGateProbe restoreLeftPair t) z := by
  intro x
  rw [←Bool.decide_congr (restore_left_gate_mark_event z t)]
  by_cases h : restoreReadCuts (restoreGateProbe ({0,1}:Finset (Fin 4)) t) z
  · have hGate : restoreReadCuts (restoreGateProbe restoreLeftPair t) z := h
    simp only [h,hGate,decide_true,restorePhysicalProbeDelta,restoreRealBit,if_true,one_mul,
      restoreRimLeftIncrement,restoreRimTwoScore,restoreRimPair,Bool.false_eq_true,if_false,
      Fin.prod_univ_four,restoreKillMask,restoreLeftPair,Finset.mem_insert,Finset.mem_singleton,eq_self_iff_true,
      show (1:Fin 4)≠0 by decide,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,false_or,true_or]
    change c*c*((x 2-c)*(x 3-c))-(x 0-c)*(x 1-c)*((x 2-c)*(x 3-c))=_
    unfold x restoreRealBit
    ring
  · have hGate : ¬restoreReadCuts (restoreGateProbe restoreLeftPair t) z := h
    simp [h,hGate,restorePhysicalProbeDelta,restoreRimLeftIncrement,restoreRealBit]

theorem restore_gate_read_weight_right_exact (c t : ℝ) (z : RestorePorts→ℝ) :
    let x (i : Fin 4) := restoreRealBit (1<z (.inl i))
    restoreRimRightIncrement c (x 0) (x 1) (x 2) (x 3)
      (decide (restorePrivateRight (fun i=>z (.inl i)) (z (.inr ())) t)) =
        restorePhysicalProbeDelta restoreRightPair c (restoreGateProbe restoreRightPair t) z := by
  intro x
  rw [←Bool.decide_congr (restore_right_gate_mark_event z t)]
  by_cases h : restoreReadCuts (restoreGateProbe ({2,3}:Finset (Fin 4)) t) z
  · have hGate : restoreReadCuts (restoreGateProbe restoreRightPair t) z := h
    simp only [h,hGate,decide_true,restorePhysicalProbeDelta,restoreRealBit,if_true,one_mul,
      restoreRimRightIncrement,restoreRimTwoScore,restoreRimPair,Bool.false_eq_true,if_false,
      Fin.prod_univ_four,restoreKillMask,restoreRightPair,Finset.mem_insert,Finset.mem_singleton,eq_self_iff_true,
      show (0:Fin 4)≠2 by decide,show (0:Fin 4)≠3 by decide,show (1:Fin 4)≠2 by decide,
      show (1:Fin 4)≠3 by decide,show (3:Fin 4)≠2 by decide,false_or,true_or]
    change (x 0-c)*(x 1-c)*(c*c)-(x 0-c)*(x 1-c)*((x 2-c)*(x 3-c))=_
    unfold x restoreRealBit
    ring
  · have hGate : ¬restoreReadCuts (restoreGateProbe restoreRightPair t) z := h
    simp [h,hGate,restorePhysicalProbeDelta,restoreRimRightIncrement,restoreRealBit]

/-- At a fixed named mark pair the true packed score decomposes
    exactly. The positive interaction is not part of either signed
    individual gate and its center correction is handled separately. -/
theorem restore_packed_three_sectors (l : Finset (Fin 4)) (z : RestorePorts→ℝ) (c t s : ℝ)
    (onL onR : Bool) (hGone : ∀ i∉l,z (.inl i)=0) :
    let life := fun i : Fin 4=>z (.inl i)
    let x (i : Fin 4) := restoreRealBit (1<life i)
    let g := onL && decide (restorePrivateLeft life (z (.inr ())) t)
    let h := onR && decide (restorePrivateRight life (z (.inr ())) s)
    restorePackedRimScore c (fun i=>decide (i∈l)) life (z (.inr ())) t s onL onR =
      ((if onL then restorePhysicalProbeDelta restoreLeftPair c (restoreGateProbe restoreLeftPair t) z else 0)+
       (if onR then restorePhysicalProbeDelta restoreRightPair c (restoreGateProbe restoreRightPair s) z else 0))+
       restoreRimInteraction c (x 0) (x 1) (x 2) (x 3) g h (decide (t<s)) := by
  intro life x g h
  have hX (i : Fin 4) : bit (decide (i∈l) && decide (1<life i))=x i := by
    by_cases hi : i∈l
    · by_cases hT : 1<life i <;> simp [bit,x,restoreRealBit,hi,hT]
    · norm_num [bit,x,restoreRealBit,life,hi,hGone i hi]
  have hL : restoreRimLeftIncrement c (x 0) (x 1) (x 2) (x 3) g =
      if onL then restorePhysicalProbeDelta restoreLeftPair c (restoreGateProbe restoreLeftPair t) z else 0 := by
    cases hL : onL
    · simp [g,hL,restoreRimLeftIncrement]
    · simpa only [g,hL,Bool.true_and,if_true,life] using restore_gate_read_weight_left_exact c t z
  have hR : restoreRimRightIncrement c (x 0) (x 1) (x 2) (x 3) h =
      if onR then restorePhysicalProbeDelta restoreRightPair c (restoreGateProbe restoreRightPair s) z else 0 := by
    cases hR : onR
    · simp [h,hR,restoreRimRightIncrement]
    · simpa only [h,hR,Bool.true_and,if_true,life] using restore_gate_read_weight_right_exact c s z
  unfold restorePackedRimScore
  dsimp only
  rw [hX 0,hX 1,hX 2,hX 3,←hL,←hR]
  have hLeft : decide (t<life 0 ∧ t<life 1 ∧ t<z (.inr ())) =
      decide (restorePrivateLeft life (z (.inr ())) t) := Bool.decide_congr Iff.rfl
  have hRight : decide (s<life 2 ∧ s<life 3 ∧ s<z (.inr ())) =
      decide (restorePrivateRight life (z (.inr ())) s) := Bool.decide_congr Iff.rfl
  rw [hLeft,hRight]
  change restoreRimTwoIncrement c (x 0) (x 1) (x 2) (x 3) g h (decide (t<s))=_
  unfold restoreRimInteraction
  ring

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleEffectivePathSupport
@[expose] public section

/-! The exact effective prefix polynomial is a readout on the specified
spoke/mark/side coordinates. This rules out accidentally using the next
(out-of-scope) side branch when declaring disjoint probes independent. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
noncomputable section

def SeparatedEffectivePath.ofTape (L : ℕ) (x : EffectivePathKey → ℝ) :
    SeparatedEffectivePath L where
  spokeDeaths i := x (0,i.val)
  factorMarks i := x (1,i.val)
  sideDeaths i := x (2,i.val)

def effectiveLeftTerm (L k : ℕ) (s : ℝ) (x : EffectivePathKey → ℝ) : ℝ :=
  let P := SeparatedEffectivePath.ofTape L x
  pathBoolWeight (decide (s < P.spokeDeaths 0)) * effectivePathProbe k P.leftSteps s

def effectiveRightTerm (L l : ℕ) (t : ℝ) (x : EffectivePathKey → ℝ) : ℝ :=
  let P := SeparatedEffectivePath.ofTape L x
  pathBoolWeight (decide (t < P.spokeDeaths (Fin.last L))) *
    effectivePathProbe l P.rightSteps t

theorem effectiveLeftTerm_determined {L k : ℕ} (s : ℝ) {x y : EffectivePathKey → ℝ}
    (hxy : ∀ i ∈ effectiveLeftReadRange k, x i = y i) :
    effectiveLeftTerm L k s x = effectiveLeftTerm L k s y := by
  have hx0 : x (0,0) = y (0,0) :=
    hxy _ ((effective_left_read_membership _ _).mpr (Or.inl ⟨rfl,Nat.zero_le _⟩))
  unfold effectiveLeftTerm
  refine congrArg₂ (· * ·) (congrArg (fun z : ℝ => pathBoolWeight (decide (s < z))) hx0) ?_
  apply effectivePathProbe_eq_of_first
  unfold SeparatedEffectivePath.leftSteps
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hiK : i < k := by
      simp only [List.length_take,List.length_ofFn] at hi
      omega
    simp only [List.getElem_take,List.getElem_ofFn,SeparatedEffectivePath.ofTape,
      Fin.val_succ]
    rw [hxy (1,i) ((effective_left_read_membership _ _).mpr (Or.inr ⟨by change (1 : Fin 3) ≠ 0; decide,hiK⟩)),
      hxy (0,i+1) ((effective_left_read_membership _ _).mpr (Or.inl ⟨rfl,by omega⟩)),
      hxy (2,i) ((effective_left_read_membership _ _).mpr (Or.inr ⟨by change (2 : Fin 3) ≠ 0; decide,hiK⟩))]

theorem effectiveRightTerm_determined {L l : ℕ} (t : ℝ) {x y : EffectivePathKey → ℝ}
    (hxy : ∀ i ∈ effectiveRightReadRange L l, x i = y i) :
    effectiveRightTerm L l t x = effectiveRightTerm L l t y := by
  have hx0 : x (0,L) = y (0,L) :=
    hxy _ ((effective_right_read_membership _ _ _).mpr (Or.inl ⟨rfl,Nat.sub_le _ _,le_rfl⟩))
  unfold effectiveRightTerm
  refine congrArg₂ (· * ·) (congrArg (fun z : ℝ => pathBoolWeight (decide (t < z))) hx0) ?_
  apply effectivePathProbe_eq_of_first
  unfold SeparatedEffectivePath.rightSteps
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < min l L := by
      simpa only [List.length_take,List.length_ofFn] using hi
    have hLo : L-l ≤ L-(i+1) := by omega
    have hHi : L-(i+1) < L := by omega
    simp only [List.getElem_take,List.getElem_ofFn,SeparatedEffectivePath.ofTape,
      Fin.val_castSucc,Fin.val_rev]
    rw [hxy (1,L-(i+1)) ((effective_right_read_membership _ _ _).mpr
        (Or.inr ⟨by change (1 : Fin 3) ≠ 0; decide,hLo,hHi⟩)),
      hxy (0,L-(i+1)) ((effective_right_read_membership _ _ _).mpr
        (Or.inl ⟨rfl,hLo,hHi.le⟩)),
      hxy (2,L-(i+1)) ((effective_right_read_membership _ _ _).mpr
        (Or.inr ⟨by change (2 : Fin 3) ≠ 0; decide,hLo,hHi⟩))]

def extendEffectiveKeyRead (s : Finset EffectivePathKey) (x : s → ℝ) :
    EffectivePathKey → ℝ := fun i => if h : i ∈ s then x ⟨i,h⟩ else 0

theorem effective_left_concrete_readout {L k : ℕ} (s : ℝ)
    (x : EffectivePathKey → ℝ) :
    effectiveLeftTerm L k s x =
      effectiveLeftTerm L k s (extendEffectiveKeyRead (effectiveLeftReadRange k) (fun i => x i)) := by
  apply effectiveLeftTerm_determined
  intro i hi
  simp [extendEffectiveKeyRead,hi]

theorem effective_right_concrete_readout {L l : ℕ} (t : ℝ)
    (x : EffectivePathKey → ℝ) :
    effectiveRightTerm L l t x =
      effectiveRightTerm L l t
        (extendEffectiveKeyRead (effectiveRightReadRange L l) (fun i => x i)) := by
  apply effectiveRightTerm_determined
  intro i hi
  simp [extendEffectiveKeyRead,hi]

theorem effective_concrete_disjoint_factorization {L k l : ℕ}
    (h : k+l < L) (s t : ℝ) (μ : EffectivePathKey → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    let A := effectiveLeftReadRange k
    let B := effectiveRightReadRange L l
    let U := A ∪ B
    (∫ x : U → ℝ, effectiveLeftTerm L k s (extendEffectiveKeyRead U x) *
        effectiveRightTerm L l t (extendEffectiveKeyRead U x)
          ∂Measure.pi (fun i : U => μ i.val)) =
      (∫ x : A → ℝ, effectiveLeftTerm L k s (extendEffectiveKeyRead A x)
          ∂Measure.pi (fun i : A => μ i.val)) *
      (∫ x : B → ℝ, effectiveRightTerm L l t (extendEffectiveKeyRead B x)
          ∂Measure.pi (fun i : B => μ i.val)) := by
  intro A B U
  rw [← effective_path_disjoint_probe_product h μ
    (fun x => effectiveLeftTerm L k s (extendEffectiveKeyRead A x))
    (fun x => effectiveRightTerm L l t (extendEffectiveKeyRead B x))]
  apply integral_congr_ae
  filter_upwards [] with x
  congr 1
  · apply effectiveLeftTerm_determined
    intro i hi
    change i ∈ A at hi
    have hu : i ∈ U := Finset.mem_union_left B hi
    simp only [extendEffectiveKeyRead,dite_eq_left hu,dite_eq_left hi]
  · apply effectiveRightTerm_determined
    intro i hi
    change i ∈ B at hi
    have hu : i ∈ U := Finset.mem_union_right A hi
    simp only [extendEffectiveKeyRead,dite_eq_left hu,dite_eq_left hi]

end
end JSP960.TrueFourCycle

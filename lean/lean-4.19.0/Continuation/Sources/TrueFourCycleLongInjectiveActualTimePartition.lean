module

public import TrueFourCycleLongInjectiveAcceptedRetainedTail
public import TrueFourCycleLongInjectiveActualMiddleProduction
public import TrueFourCycleLongInjectiveActualDeepProduction
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Literal positive support card, on the original direct roster. The
common history is counted once, including its final shared birth. -/
theorem longInjective_native_positive_length
    (N d k : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject)
    (h : offShortOriginalAdmitted (liveProposals (physicalCompleteOffers N) G)
      z.1 d k z.2.2 z.2.1.1 z.2.1.2) :
    degreeGateNativePositiveCount N d G z=z.2.1.1.length+(z.2.1.2.length-(k+1)) := by
  let T := liveProposals (physicalCompleteOffers N) G
  let W := z.2.1.1
  let V := z.2.1.2
  obtain ⟨hW,hV,_⟩ := (h.2.2 k).mpr (by omega)
  exact degree_gate_actual_fork_exact_card T d z.1 none (W,z.2.2) (V,z.2.2)
    ((degree_gate_direct_roster_spec T d z.1 none W z.2.2).mpr h.1)
    ((degree_gate_direct_roster_spec T d z.1 none V z.2.2).mpr h.2.1) (k+1)
    (Nat.succ_le_of_lt hW) (Nat.succ_le_of_lt hV) h.2.2

/-- Deep is the actual residual-depth complement of *both* regular
arm inequalities. The positive-support filter is evaluated before
testing this branch and remains independent of the good schedule. -/
theorem longInjective_native_middle_deep_exact
    (N d q J : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject) :
    (J < degreeGateNativePositiveCount N d G z) ↔
      DegreeGateMiddleMark N d q J G z ∨
      (J < degreeGateNativePositiveCount N d G z ∧ DegreeGateDeepMark d q z) := by
  unfold DegreeGateMiddleMark DegreeGateDeepMark
  constructor
  · intro hJ
    by_cases hA : q+z.2.1.1.length+1≤d
    · by_cases hB : q+z.2.1.2.length+1≤d
      · exact Or.inl ⟨hJ,hA,hB⟩
      · exact Or.inr ⟨hJ,by have H := le_max_right z.2.1.1.length z.2.1.2.length; omega⟩
    · exact Or.inr ⟨hJ,by have H := le_max_left z.2.1.1.length z.2.1.2.length; omega⟩
  · exact fun h=>h.elim And.left And.left

theorem longInjective_native_middle_deep_disjoint
    (N d q J : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject) :
    DegreeGateMiddleMark N d q J G z→¬DegreeGateDeepMark d q z := by
  unfold DegreeGateMiddleMark DegreeGateDeepMark
  intro hM hD
  have hL := hM.2.1
  have hR := hM.2.2
  rw [le_max_iff] at hD
  exact hD.elim (fun h=>by omega) (fun h=>by omega)

/-- Avoids the genuine overlap of deep with small positive size
when d has not yet been enlarged. All three indicators are exactly
disjoint with the stated positive and residual cutoffs. -/
theorem longInjective_native_time_split_scalar
    (N d q J : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject) (f : ℝ) :
    f=(if degreeGateNativePositiveCount N d G z≤J then f else 0)+
      (if DegreeGateMiddleMark N d q J G z then f else 0)+
      (if J<degreeGateNativePositiveCount N d G z ∧ DegreeGateDeepMark d q z then f else 0) := by
  by_cases h : degreeGateNativePositiveCount N d G z≤J
  · have hM : ¬DegreeGateMiddleMark N d q J G z := fun hh=>(not_lt_of_ge h) hh.1
    have hD : ¬(J<degreeGateNativePositiveCount N d G z ∧ DegreeGateDeepMark d q z) :=
      fun hh=>(not_lt_of_ge h) hh.1
    simp [h,hM,hD]
  · rcases (longInjective_native_middle_deep_exact N d q J G z).1 (lt_of_not_ge h) with hM|hD
    · have hD : ¬(J<degreeGateNativePositiveCount N d G z ∧ DegreeGateDeepMark d q z) :=
        fun hd=>longInjective_native_middle_deep_disjoint N d q J G z hM hd.2
      simp [h,hM,hD]
    · have hM : ¬DegreeGateMiddleMark N d q J G z :=
        fun hm=>longInjective_native_middle_deep_disjoint N d q J G z hm hD.2
      simp [h,hM,hD]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

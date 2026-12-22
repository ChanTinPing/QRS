module

public import TrueFourCycleIndependentOffShortActualStoppedRelaxationPort
public import TrueFourCycleIndependentOffShortActualConcreteRetainedEndpoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem offShortGuardedFiniteSum {I : Type*} (U : Finset I)
    (N i : ℕ) (good : ℕ→Graph→Prop) (f : I→Graph→ℝ) :
    guardedHostMean (physicalCompleteOffers N) good (fun G=>∑ j∈U,f j G) i 0
      (physicalCompleteGraph N) =
    ∑ j∈U, guardedHostMean (physicalCompleteOffers N) good (f j) i 0
      (physicalCompleteGraph N) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_mul] using
      guardedHostMean_mul (physicalCompleteOffers N) good (fun _=> (0:ℝ)) 0 i 0
        (physicalCompleteGraph N)
  | insert j U hj ih =>
    simp only [Finset.sum_insert hj]
    rw [degree_gate_guarded_mean_add,ih]

/-- Sum the already priced three-list debt over precisely the ordered
length cells of the original second moment. No sign is used after
the absolute value is taken. -/
theorem off_short_actual_second_moment_on_guard
    (N i d B L J : ℕ) (base : Offer) (dial h : ℝ) (hh : 0<h)
    (hEq : h=wheelCutDensity N (lowerCommonM₀ N) i)
    (hD : J<d) (hq : 0≤degreeGateModelQ h 1)
    (good : ℕ→Graph→Prop)
    (hG : ∀ G,good i G→G.toFinset⊆(physicalCompleteGraph N).toFinset ∧
      ∀ f : CutEdge G,f.val.1≤f.val.2)
    (p : ℕ→ℕ→ℝ)
    (hPay : ∀ a∈range (L+1),∀ b∈range (L+1),
      guardedHostMean (physicalCompleteOffers N) good
        (fun G=>offShortActualStopRelaxationPortCost N d B J a b G h) i 0
        (physicalCompleteGraph N)≤p a b) :
    guardedHostMean (physicalCompleteOffers N) good
      (offShortActualHostDebt N i d B L J base dial 1) i 0 (physicalCompleteGraph N) ≤
      ∑ a∈range (L+1),∑ b∈range (L+1),p a b := by
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N) good _
    (fun G=>∑ a∈range (L+1),∑ b∈range (L+1),offShortActualStopRelaxationPortCost N d B J a b G h)
    0 i (physicalCompleteGraph N) (fun G hg=>?_)).trans ?_
  · obtain ⟨hComplete,hSort⟩ := hG G (by simpa using hg)
    simp only [offShortActualHostDebt,dite_eq_left hSort,show (1:Fin 3)≠0 by decide,ite_false,ite_true,←hEq]
    refine (Finset.sum_le_sum (s:=Finset.univ)
      (fun e _=>off_short_actual_root_relaxation_debt_rejected_words N d B L J G
        base e hSort hComplete hD h hh hq)).trans_eq ?_
    unfold offShortActualStopRelaxationPortCost
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
  · rw [offShortGuardedFiniteSum]
    apply Finset.sum_le_sum
    intro a ha
    rw [offShortGuardedFiniteSum]
    exact Finset.sum_le_sum (fun b hb=>hPay a ha b hb)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

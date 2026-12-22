module

public import TrueFourCycleIndependentOffShortActualSameRootSignedBound
public import TrueFourCycleIndependentOffShortOriginalRejectedAllRootsStopped
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Exact disjoint partition of a concrete relaxed backward port.
The upper cut is the original total positive cutoff k+1+a+b≤J.
The bad-coordinate case comes *after* the two cut tests; thus a
cut path with an old label is not paid twice. -/
theorem off_short_relaxed_path_partition_at_port
    {G : Graph} {T : Finset Offer} (s : OffFreshBackwardState G)
    (A : Finset (List (OffFreshBackwardMove G T)))
    (B J a b : ℕ) (w : List (OffFreshBackwardMove G T)→ℝ) :
    (∑ x∈A,w x) =
      (∑ x∈A.filter (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
        ∀ i,¬offFreshActualBadLabelAt s W i),w x)+
      (∑ x∈A.filter (fun W=>W.length<B),w x)+
      (∑ x∈A.filter (fun W=>B≤W.length ∧ J<W.length+1+a+b),w x)+
      (∑ x∈A.filter (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
        ¬∀ i,¬offFreshActualBadLabelAt s W i),w x) := by
  classical
  simp only [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hB : B≤x.length
  · by_cases hJ : x.length+1+a+b≤J
    · by_cases hBad : ∀ i,¬offFreshActualBadLabelAt s x i
      · simp [hB,hJ,hBad,not_lt_of_ge hB,not_lt_of_ge hJ]
      · simp [hB,hJ,hBad,not_lt_of_ge hB,not_lt_of_ge hJ]
    · simp [hB,hJ,not_lt_of_ge hB,lt_of_not_ge hJ]
  · simp [hB,lt_of_not_ge hB]

/-- The actual bad-coordinate event is always at a real position.
This connects the partition to the native tagged first-step payment. -/
theorem off_short_old_label_lt_length
    {G : Graph} {T : Finset Offer} (W : List (OffFreshBackwardMove G T)) :
    ∀ (s : OffFreshBackwardState G) j, offFreshActualBadLabelAt s W j→j<W.length := by
  induction W with
  | nil => intro s j h; cases j <;> exact h.elim
  | cons a W ih =>
    intro s j h
    cases j with
    | zero => simp
    | succ j =>
      exact Nat.succ_lt_succ (ih (offFreshShortBackwardEnroll s a) j h)

theorem off_short_rejected_retained_has_valid_first
    {G : Graph} {T : Finset Offer} (s : OffFreshBackwardState G)
    (W : List (OffFreshBackwardMove G T)) (h : ¬∀ i,¬offFreshActualBadLabelAt s W i) :
    ∃ j<W.length,offFreshActualBadLabelAt s W j := by
  push Not at h
  obtain ⟨j,hj⟩ := h
  exact ⟨j,off_short_old_label_lt_length W s j hj,hj⟩


/-- Put the literal signed ForkMass into the rejection partition.
The unsigned payment of each removed class is valid without using
any cancellation within that class. -/
theorem off_short_actual_relaxation_debt_bound
    {G : Graph} {T : Finset Offer} (s : OffFreshBackwardState G)
    (A : Finset (List (OffFreshBackwardMove G T))) (B J a b : ℕ)
    (h q : ℝ) (hh : 0<h) (hq : 0≤q) :
    let w (W : List (OffFreshBackwardMove G T)) :=
      (-1:ℝ)^(W.length+1+a+b)*q*degreeGateForkMass h a b (W.length+1) 1
    let mass (W : List (OffFreshBackwardMove G T)) :=
      q*degreeGateForkMass h a b (W.length+1) 1
    |(∑ W∈A.filter (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
         ∀ i,¬offFreshActualBadLabelAt s W i),w W)-(∑ W∈A,w W)|≤
      (∑ W∈A.filter (fun W=>W.length<B),mass W)+
      (∑ W∈A.filter (fun W=>B≤W.length ∧ J<W.length+1+a+b),mass W)+
      (∑ W∈A.filter (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
        ¬∀ i,¬offFreshActualBadLabelAt s W i),mass W) := by
  intro w mass
  rw [off_short_relaxed_path_partition_at_port s A B J a b w]
  rw [show ∀ x y z t : ℝ, x-(x+y+z+t)=-(y+z+t) by intros; ring,abs_neg]
  have hAbs (W : List (OffFreshBackwardMove G T)) : |w W|=mass W := by
    simp [w,mass,abs_mul,abs_pow,abs_of_nonneg hq,
      abs_of_nonneg (degree_gate_fork_mass_pos h hh a b (W.length+1))]
  let H := A.filter (fun W=>W.length<B)
  let K := A.filter (fun W=>B≤W.length ∧ J<W.length+1+a+b)
  let R := A.filter (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
    ¬∀ i,¬offFreshActualBadLabelAt s W i)
  have hPay (L : Finset (List (OffFreshBackwardMove G T))) :
      |∑ W∈L,w W| ≤ ∑ W∈L,mass W := by
    simpa only [hAbs] using Finset.abs_sum_le_sum_abs w L
  change |(∑ W∈H,w W)+(∑ W∈K,w W)+(∑ W∈R,w W)| ≤
    (∑ W∈H,mass W)+(∑ W∈K,mass W)+(∑ W∈R,mass W)
  have hHK : |(∑ W∈H,w W)+(∑ W∈K,w W)| ≤
      (∑ W∈H,mass W)+(∑ W∈K,mass W) :=
    (abs_add_le (∑ W∈H,w W) (∑ W∈K,w W)).trans (add_le_add (hPay H) (hPay K))
  exact (abs_add_le ((∑ W∈H,w W)+(∑ W∈K,w W)) (∑ W∈R,w W)).trans
    (add_le_add hHK (hPay R))

end
end JSP960.TrueFourCycle

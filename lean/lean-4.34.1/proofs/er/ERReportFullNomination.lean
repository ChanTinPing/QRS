module

public import ERReportNominationMix
@[expose] public section

/-! Actual D2 can be averaged across the entire original uniformly
chosen hole law without treating its public type as independent.
This transports arbitrary common full physical joint emissions. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A Z Y S T O : Type} [Fintype A] [Fintype Z] [Fintype S] [Nonempty S]
    [Fintype T] [Fintype O] {rev : A → A} {m h H : ℕ} [NeZero H]
    (B : SingleStage rev Z Y S m h H) (tag : S → Y → T)

private theorem positive_nomination_rate : 0 < (H:ℝ)/Fintype.card S :=
  div_pos (by exact_mod_cast NeZero.pos H) (by exact_mod_cast (Fintype.card_pos (α:=S)))

def actualNominationLaw : Probe.Law (S × T) where
  w x := (Probe.uniform S).w x.1 * exactNominationWeight B tag x.1 x.2 /
    ((H:ℝ)/Fintype.card S)
  nonneg x := by
    apply div_nonneg _ (positive_nomination_rate (H := H) (S := S)).le
    exact mul_nonneg ((Probe.uniform S).nonneg x.1)
      (mul_nonneg (Pins.mem _ _).1 (Pins.mem _ _).1)
  total := by
    rw [← Finset.sum_div,Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    change avg (Probe.uniform S) (fun r => ∑ τ : T, exactNominationWeight B tag r τ) /
      ((H:ℝ)/Fintype.card S) = 1
    rw [exact_typed_nomination_mass]
    exact div_self (positive_nomination_rate (H := H) (S := S)).ne'

def actualUniformHoleEmit (emit : B.Hidden → S → Probe.Law O) : Probe.Law O :=
  SATGraph.mix B.original (fun x =>
    SATGraph.mix (Probe.uniform {i : S // (B.state x).Hole i}) (fun r => emit x r.val))

def actualTypedBranchEmit (emit : B.Hidden → S → Probe.Law O) (b : S × T) : Probe.Law O :=
  SATGraph.mix (trulyRootedNomination B tag b.1 b.2) (fun x => emit x b.1)

theorem full_uniform_hole_emission (emit : B.Hidden → S → Probe.Law O) :
    actualUniformHoleEmit B emit =
      SATGraph.mix (actualNominationLaw B tag) (actualTypedBranchEmit B tag emit) := by
  apply law_ext
  intro F
  simp only [actualUniformHoleEmit,actualTypedBranchEmit,SATGraph.avg_mix]
  rw [uniform_hole_by_true_typed_nomination B tag (fun x r => avg (emit x r) F)]
  unfold avg
  rw [Fintype.sum_prod_type,Finset.sum_div]
  apply sum_congr rfl
  intro r _
  rw [Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro t _
  simp only [actualNominationLaw]
  ring

/-- One bound per genuine (possibly dependent) original physical branch
suffices for the full source. No substitution of asymptotic socket
weights is made here; that is the genuine return/Palm leg. -/
theorem full_uniform_hole_splice (emit : B.Hidden → S → Probe.Law O)
    (target : S × T → Probe.Law O) {ε : ℝ}
    (h : ∀ x : S × T, 0 < (actualNominationLaw B tag).w x →
      posteriorL1 (actualTypedBranchEmit B tag emit x) (target x) ≤ ε) :
    posteriorL1 (actualUniformHoleEmit B emit) (SATGraph.mix (actualNominationLaw B tag) target) ≤ ε := by
  rw [full_uniform_hole_emission B tag emit]
  refine (lawL1_same_prefix _ _ _).trans ?_
  let q := actualNominationLaw B tag
  change avg q (fun x => posteriorL1 (actualTypedBranchEmit B tag emit x) (target x)) ≤ ε
  unfold avg
  rw [← one_mul ε,← q.total,Finset.sum_mul]
  apply sum_le_sum
  intro x hx
  obtain hz|hp := (q.nonneg x).eq_or_lt
  · rw [← hz,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hp) hp.le

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.full_uniform_hole_splice

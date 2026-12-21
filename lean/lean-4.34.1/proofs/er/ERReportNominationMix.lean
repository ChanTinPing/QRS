module

public import ERReportSample
public import ERReportStageNamed
@[expose] public section

/-! Exact recombination of the original uniformly exposed physical hole
over deterministic address branches and public type branches. Null
branches contribute zero; their fallback posterior is never mistaken
for a true rooted word. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.SATGraph.Pairing
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A Z Y S T : Type} [Fintype A] [Fintype Z] [Fintype S] [Nonempty S]
    [Fintype T] {rev : A → A} {m h H : ℕ} [NeZero H]
    (B : SingleStage rev Z Y S m h H) (tag : S → Y → T)

def publicNomination (r : S) (τ : T) (x : B.Hidden) : Prop := tag r (B.label (B.raw x)) = τ

def typedNomination (r : S) (τ : T) : Probe.Law B.Hidden :=
  after B.original (keep (publicNomination B tag r τ))

def trulyRootedNomination (r : S) (τ : T) : Probe.Law B.Hidden :=
  after (typedNomination B tag r τ) (keep (stageNamedHole B r))

def exactNominationWeight (r : S) (τ : T) : ℝ :=
  prob B.original (keep (publicNomination B tag r τ)) *
    prob (typedNomination B tag r τ) (keep (stageNamedHole B r))

omit [Nonempty S] [NeZero H] in
theorem weighted_named_type_avg (r : S) (f : B.Hidden → ℝ) :
    avg B.original (fun x => if (B.state x).Hole r then f x else 0) =
      ∑ τ : T, exactNominationWeight B tag r τ * avg (trulyRootedNomination B tag r τ) f := by
  unfold exactNominationWeight trulyRootedNomination typedNomination
  simp_rw [mul_assoc,bayes,← SATGraph.avg_sum]
  apply congrArg (avg B.original)
  funext x
  have q : ∑ τ : T, (keep (publicNomination B tag r τ)).bit x = 1 := by
    simp only [keep,publicNomination]
    rw [sum_eq_single (tag r (B.label (B.raw x)))]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [← Finset.sum_mul,q,one_mul]
  by_cases hs : (B.state x).Hole r <;> simp [keep,stageNamedHole,hs]

/-- The original uniform physical-hole read is exactly a mixture of
typed fixed-address rooted laws, all with their true realized weights
and on the same original graph/word (including downstream pin reads). -/
theorem uniform_hole_by_true_typed_nomination (F : B.Hidden → S → ℝ) :
    avg B.original (fun x => avg (Probe.uniform {s : S // (B.state x).Hole s})
      (fun s => F x s.val)) =
    avg (Probe.uniform S) (fun r => ∑ τ : T,
      exactNominationWeight B tag r τ * avg (trulyRootedNomination B tag r τ) (fun x => F x r)) /
      ((H:ℝ)/Fintype.card S) := by
  have hp : 0 < (H:ℝ)/Fintype.card S :=
    div_pos (by exact_mod_cast NeZero.pos H) (by exact_mod_cast (Fintype.card_pos (α := S)))
  apply (eq_div_iff hp.ne').2
  rw [mul_comm,← original_root_mass B F,Probe.swap]
  apply congrArg (avg (Probe.uniform S))
  funext r
  exact weighted_named_type_avg B tag r (fun x => F x r)

theorem exact_typed_nomination_mass :
    avg (Probe.uniform S) (fun r => ∑ τ : T, exactNominationWeight B tag r τ) =
      (H:ℝ)/Fintype.card S := by
  have h := uniform_hole_by_true_typed_nomination B tag (fun _ _ => (1:ℝ))
  simp only [avg_const,mul_one] at h
  have hp : 0 < (H:ℝ)/Fintype.card S :=
    div_pos (by exact_mod_cast NeZero.pos H) (by exact_mod_cast (Fintype.card_pos (α := S)))
  simpa only [one_mul] using ((eq_div_iff hp.ne').mp h).symm

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.uniform_hole_by_true_typed_nomination
#print axioms Response.ERLower.ReportFixed.exact_typed_nomination_mass

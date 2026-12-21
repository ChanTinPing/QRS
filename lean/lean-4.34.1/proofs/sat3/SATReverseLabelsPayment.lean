module

public import SATReverseActualHistoryCost
@[expose] public section

/-! Only live sockets contribute. The pair of terminal labels recovers
all their earlier levels; no extra factor for possible prefixes. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem liveEdge_last (n : ℕ) (b : SignedLiteralEdgeReport n)
    (h : (nativeLiteralWordSides n).portMass b ≠ 0) :
    b.2=literalEdgeReportFromLast n (edgeLastSymbol n b.2) := by
  have hc : wordSocketLaw (actualClauseSignedWordLaw n) {b} ≠ 0 := by
    rw [actualClauseSigned_socket]
    exact h
  have hp := (reachedSignedClause_cell_valid n b.1 b.2 hc).1
  by_contra hn
  apply hp
  have he : rootPublicCell n b.2=ᵐ[rootedClauseWarningLaw] (∅ : Set LiteralEdgeWorld) := by
    filter_upwards [literalEdgeReportFromLast_ae n] with w hw
    constructor
    · intro hq
      have hEq : literalEdgeReport n w=b.2 := hq
      apply False.elim
      apply hn
      calc b.2 = literalEdgeReport n w := hEq.symm
           _ = literalEdgeReportFromLast n (edgeLastSymbol n (literalEdgeReport n w)) := hw
           _ = literalEdgeReportFromLast n (edgeLastSymbol n b.2) := by rw [hEq]
    · exact False.elim
  exact (measure_congr he).trans measure_empty

abbrev LastTriple (n : ℕ) := Bool × VariableLabel n × ClauseLabel n

def lastTriple (n : ℕ) (b : SignedLiteralEdgeReport n) : LastTriple n :=
  (b.1,edgeLastVariable n b.2,edgeLastClause n b.2)

theorem live_lastTriple_injective (n : ℕ) (a b : SignedLiteralEdgeReport n)
    (ha : (nativeLiteralWordSides n).portMass a ≠ 0)
    (hb : (nativeLiteralWordSides n).portMass b ≠ 0)
    (he : lastTriple n a=lastTriple n b) : a=b := by
  have hl : edgeLastSymbol n a.2=edgeLastSymbol n b.2 :=
    congrArg (fun t : LastTriple n=>((t.2.1.1,t.2.2.1),(t.2.1.2,t.2.2.2))) he
  refine Prod.ext (congrArg (fun t : LastTriple n=>t.1) he) ?_
  exact (liveEdge_last n a ha).trans ((congrArg (literalEdgeReportFromLast n) hl).trans
    (liveEdge_last n b hb).symm)

theorem lastTriple_pay (n : ℕ) (f : SignedLiteralEdgeReport n→ℝ≥0∞) (g : LastTriple n→ℝ≥0∞)
    (hz : ∀ a,(nativeLiteralWordSides n).portMass a = 0 → f a=0)
    (hle : ∀ a,(nativeLiteralWordSides n).portMass a ≠ 0 → f a≤g (lastTriple n a)) :
    (∑' a,f a) ≤ ∑' t,g t := by
  let F := fun (a : SignedLiteralEdgeReport n) (t : LastTriple n) =>
    if lastTriple n a=t then f a else 0
  have he a : f a=∑' t,F a t := by
    rw [tsum_eq_single (lastTriple n a)]
    · exact (ite_eq_left rfl).symm
    · intro t h
      exact ite_eq_right (Ne.symm h)
  rw [show (∑' a,f a) = ∑' a,∑' t,F a t from tsum_congr he,(_root_.tsum_comm (α := ENNReal))]
  apply (_root_.tsum_le_tsum (α := ENNReal))
  intro t
  dsimp only
  by_cases h : ∃ a,(nativeLiteralWordSides n).portMass a≠0 ∧ lastTriple n a=t
  · obtain ⟨a,ha,rfl⟩ := h
    rw [tsum_eq_single a]
    · simpa only [F,ite_true] using hle a ha
    · intro b hba
      by_cases hb : (nativeLiteralWordSides n).portMass b=0
      · simp [F,hz b hb]
      exact ite_eq_right fun e=>hba (live_lastTriple_injective n b a hb ha e)
  · have hz' (a : SignedLiteralEdgeReport n) : F a t=0 := by
      unfold F
      split
      · rename_i ha
        exact hz a (by by_contra hx; exact h ⟨a,hx,ha⟩)
      · rfl
    simp only [hz',tsum_zero]
    exact bot_le

#print axioms lastTriple_pay
end Response.SATModel.ReverseReport

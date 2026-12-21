module

public import SATReverseReplyKL
public import SATReverseHistoryVanish
@[expose] public section

/-! No clock or degree cutoff. The path reversal is applied to the
recursive information bill of the original fixed channel itself. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory InformationTheory Filter
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {v : List RouteDigit} {a b : SignedLiteralEdgeReport d}
open Finset
namespace FullReader
variable {Γ : SignedReports d} (E : FullReader Γ)

theorem root_charge (h : CountableFixed d Γ) (s : Bool) (r : ℕ)
    (a : SignedLiteralEdgeReport d) :
    let W := nativeLiteralWordSides d
    let F := physicalPathCharge d s (ancestorCuts d) a
    W.portMass a * klDiv (h.reply s a : Measure (Output d)) (E.compareReply h r [] s a : Measure (Output d)) ≤
      W.portMass a * ∑ k∈range (r+1),actualRouteRead W (nativeAlternating k s) a F := by
  intro W F
  by_cases ha : W.portMass a=0
  · rw [ha,zero_mul,zero_mul]
  · apply mul_le_mul_right
    have hh := E.compareReply_kl h s r (.nil a) ha
    dsimp only at hh
    rw [nativeRoutedPotential_sum] at hh
    exact hh

theorem fixedReply_price (h : CountableFixed d Γ) (s : Bool) (r : ℕ) :
    (∑' a,(nativeLiteralWordSides d).portMass a *
      klDiv (h.reply s a : Measure (Output d)) (E.compareReply h r [] s a : Measure (Output d))) ≤
        samplerEnvelope d := by
  let W := nativeLiteralWordSides d
  let F := physicalPathCharge d s (ancestorCuts d)
  refine ((_root_.tsum_le_tsum (α := ENNReal)) (E.root_charge h s r)).trans ?_
  change (∑' a,W.portMass a * ∑ k∈range (r+1),
    actualRouteRead W (nativeAlternating k s) a (F a)) ≤ _
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _=>(CompleteLattice.summable (α := ℝ≥0∞)))]
  refine le_trans ?_ (((_root_.sum_le_tsum (α := ENNReal)) (range (r+1))).trans (paidAncestor_total d))
  refine sum_le_sum (fun k _=>?_ )
  rw [actualRouteRead_paid_reversal W (nativeAlternating k s) F]
  exact ((_root_.tsum_le_tsum (α := ENNReal)) (physicalAddressBound d s (ancestorCuts d) k)).trans
    (actualAddressBill_sum d k s)

#print axioms fixedReply_price
end FullReader

theorem CountableFixed.blind_price {Γ : SignedReports d} (h : CountableFixed d Γ) (s : Bool) :
    ∃ Q : SignedLiteralEdgeReport d→ProbabilityMeasure (Output d),
      (∀ a b,Agrees d s [] a b → Q a=Q b) ∧
      (∑' a,(nativeLiteralWordSides d).portMass a *
        klDiv (h.reply s a : Measure (Output d)) (Q a : Measure (Output d))) ≤ samplerEnvelope d := by
  obtain ⟨E⟩ := h.has_reader
  exact ⟨E.compareReply h (2*d+1) [] s,
    fun _ _ he=>E.compareReply_same h _ (by simp) he,E.fixedReply_price h s _⟩

#print axioms CountableFixed.blind_price
end Response.SATModel.ReverseReport

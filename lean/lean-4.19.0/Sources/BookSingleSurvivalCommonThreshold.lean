module

public import BookSingleSurvivalGlobalThreshold
public import BookSingleSurvivalJointRankLaw
public import BookSingleSurvivalAggregateAsymptotic
@[expose] public section

/-! # The common-prefix interface for both original global thresholds -/
namespace JSP960.BookSingleSurvival.CommonThreshold
open Filter Topology
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly JSP960.CodegreeAsymptotic JSP960.CodegreeDistinctOverlap
open Catalog PrefixMixture GatedMoment GlobalRankLaw GlobalThreshold JointRankLaw RankPermutation AggregateAsymptotic
open scoped BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- A single designated cut and a single common good-prefix event.
Both lower and upper thresholds must use this same data. -/
structure CommonPrefixData where
  proposals : ℕ → Finset Offer
  initial : ℕ → Graph
  nodup : ∀ n, (initial n).Nodup
  cut : ℕ → ℕ
  guard : ℕ → ℕ → Graph → Prop
  vertices : ℕ → Finset ℕ
  vertexCount : ∀ n, (vertices n).card = n

namespace CommonPrefixData

abbrev Mixed (M : CommonPrefixData) (n : ℕ) :=
  MixedOutcome (M.proposals n) (M.cut n) (M.initial n)

def law (M : CommonPrefixData) (n : ℕ) : OutcomeLaw (Mixed M n) :=
  mixedLaw (M.proposals n) (M.cut n) (M.initial n)

def tracePass (M : CommonPrefixData) (n : ℕ) : Mixed M n → Bool :=
  mixedGood (M.proposals n) (M.cut n) 0 (M.initial n) (M.guard n)

def bookPass (M : CommonPrefixData) (n : ℕ) : Mixed M n → Book ℕ → Bool :=
  mixedUngatedHit (M.proposals n) (M.cut n) (M.initial n)

def globalRank (M : CommonPrefixData) (n : ℕ) :=
  (Fintype.equivFin (OfferType (M.proposals n).toList)).symm

def oneRankThreshold (M : CommonPrefixData) (n k : ℕ) : ℝ :=
  prob (rankOutcomeLaw (M.globalRank n)) (fun r =>
    codegreeHit (M.vertices n) k (terminalGraph (M.initial n) Subtype.val r))

end CommonPrefixData
open CommonPrefixData

theorem oneRankThreshold_eq_bookHit (M : CommonPrefixData) (n k : ℕ) :
    oneRankThreshold M n k =
      hitProb (M.law n) (allSecondBooks (M.vertices n) k) (M.bookPass n) := by
  let T := M.proposals n
  let h := M.cut n
  let g := M.initial n
  let U := M.vertices n
  calc
    _ = prob (mixedLaw T h g) (fun w => codegreeHit U k (mixedGraph T h g w)) :=
      (mixed_terminal_probability_eq_one_rank T h g (M.nodup n) (codegreeHit U k) (M.globalRank n)).symm
    _ = _ := by
      rw [mixed_codegree_hit_eq_threshold]
      exact (hitProb_eq_graph_threshold (mixedLaw T h g) U k
        (fun w x y => edge x y ∈ mixedGraph T h g w)).symm

/-- A prefix-only probability also transfers under the same original
global rank; this uses the genuinely joint law, not merely terminal
graph equality. -/
theorem bad_probability_on_one_rank (M : CommonPrefixData) (n : ℕ) :
    prob (M.law n) (fun w => !M.tracePass n w) =
      prob (rankOutcomeLaw (M.globalRank n)) (fun r =>
        !decide (traceGood (M.guard n) 0 (M.initial n)
          (acceptedTrace (M.cut n) (scan (M.initial n) (rankList r)).2))) :=
  mixed_joint_probability_eq_one_rank (M.proposals n) (M.cut n) (M.initial n) (M.nodup n)
    (fun w _ => !decide (traceGood (M.guard n) 0 (M.initial n) w)) (M.globalRank n)

/-- Conditional end-to-end interface for the actual original rank
law. None of these asymptotic estimates is implicit: the common guard
must succeed, the finite first moment must be relatively calibrated,
and distinct/overlapping pair and high-k single upper tails must be
supplied on exactly this guard. The two coefficients may be any
fixed cLow<2<cHigh. -/
theorem original_rank_upper_and_lower_threshold (M : CommonPrefixData)
    {cLow cHigh lambda₀ invConstant : ℝ} (hc : 0 < cLow) (hc₂ : cLow < 2)
    (hcHigh : 2 < cHigh) (hl : 0 < lambda₀) (hInvC : 1 ≤ invConstant)
    (p lowerErr separatedErr overlapMult upperErr : ℕ → ℝ)
    (hP : ∀ᶠ n in atTop,
      0 < p n ∧ (p n)^2 = lambda₀/n ∧ (p n)⁻¹ ≤ invConstant*Real.sqrt n)
    (hSep : ∀ᶠ n in atTop, 0 ≤ separatedErr n)
    (hMult : ∀ᶠ n in atTop, 0 < overlapMult n)
    (hLowRate : Tendsto lowerErr atTop (𝓝 0))
    (hSepRate : Tendsto separatedErr atTop (𝓝 0))
    (hMultRate : Tendsto (fun n => Real.log (overlapMult n)/Real.log (n:ℝ)) atTop (𝓝 0))
    (hUpperRate : Tendsto upperErr atTop (𝓝 0))
    (hBad : Tendsto (fun n => prob (M.law n) (fun w => !M.tracePass n w)) atTop (𝓝 0))
    (hAggregate : ∀ᶠ n in atTop,
      (1-lowerErr n)*mass (M.vertices n).card (tipCount cLow n) (p n) ≤
        first (M.law n) (allSecondBooks (M.vertices n) (tipCount cLow n))
          (gateHit (M.tracePass n) (M.bookPass n)))
    (hPair : ∀ᶠ n in atTop,
      RelativeBookSurvival (M.law n) (M.vertices n) (tipCount cLow n)
        (gateHit (M.tracePass n) (M.bookPass n)) (p n) 1 (separatedErr n) (overlapMult n))
    (hSingleUpper : ∀ᶠ n in atTop, ∀ b ∈ allSecondBooks (M.vertices n) (tipCount cHigh n),
      prob (M.law n) (fun w => M.tracePass n w && M.bookPass n w b) ≤
        (1+upperErr n)*(p n)^(2*tipCount cHigh n)) :
    Tendsto (fun n => M.oneRankThreshold n (tipCount cLow n)) atTop (𝓝 1) ∧
    Tendsto (fun n => M.oneRankThreshold n (tipCount cHigh n)) atTop (𝓝 0) := by
  have hL := lower_threshold_of_aggregate_first hc hc₂ hl hInvC M.law M.vertices M.vertexCount
    (fun n => gateHit (M.tracePass n) (M.bookPass n)) p lowerErr separatedErr overlapMult
    hP hSep hMult hLowRate hSepRate hMultRate hAggregate hPair
  have hU := upper_threshold_of_relative_survival hcHigh hl M.law M.vertices M.vertexCount
    M.tracePass M.bookPass p upperErr (hP.mono (fun _ h => h.2.1)) hUpperRate hBad hSingleUpper
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
    · exact Filter.Eventually.of_forall (fun n => by
        rw [oneRankThreshold_eq_bookHit]
        exact gated_hitProb_le (M.law n) _ (M.tracePass n) (M.bookPass n))
    · exact Filter.Eventually.of_forall (fun n => by
        rw [oneRankThreshold_eq_bookHit]
        exact (hitProb_mem_Icc (M.law n) _ (M.bookPass n)).2)
  · exact hU.congr (fun n => (oneRankThreshold_eq_bookHit M n (tipCount cHigh n)).symm)

end
end JSP960.BookSingleSurvival.CommonThreshold


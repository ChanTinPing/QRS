module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
@[expose] public section

/-!
# Maximum codegree after random triangle removal

Start with the complete graph on the vertices `0, …, n-1`. At every step,
delete all three edges of a uniformly chosen current triangle. Stop when
there are no triangles. The maximum common-neighbour count of an unordered
pair in the terminal graph, divided by `log n / log (log n)`, converges in
probability to two (Theorem 3 of *What survives random triangle removal?*).
-/

open scoped BigOperators Topology

namespace JSP960.TerminalInvariants

/-- An undirected edge is recorded with its smaller endpoint first. -/
abbrev Edge := ℕ × ℕ

/-- The deletion process preserves this list of distinct edge records. -/
abbrev Graph := List Edge

end JSP960.TerminalInvariants

namespace JSP960.RemovalProcess

open TerminalInvariants

local instance instBEqEdge_removalProcess : BEq Edge := instBEqOfDecidableEq

/-- One triangle, listed in increasing vertex order. -/
structure Offer where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : a < b
  bc : b < c

/-- A triangle can be chosen when each of its edges is still present. -/
def Eligible (g : Graph) (t : Offer) : Prop :=
  (t.a, t.b) ∈ g ∧ (t.b, t.c) ∈ g ∧ (t.a, t.c) ∈ g

-- The proof module uses Lean's core order instance in this membership test.
attribute [-instance] instIsPartialOrder_mathlib in
instance (g : Graph) (t : Offer) : Decidable (Eligible g t) :=
  inferInstanceAs (Decidable ((_ : Edge) ∈ g ∧ (_ : Edge) ∈ g ∧ (_ : Edge) ∈ g))

/-- Delete exactly the three edges of the chosen triangle. -/
def removeOffer (g : Graph) (t : Offer) : Graph :=
  ((g.erase (t.a, t.b)).erase (t.b, t.c)).erase (t.a, t.c)

end JSP960.RemovalProcess

namespace JSP960.RemovalTerminalLaw

open TerminalInvariants RemovalProcess

/-- The complete set of eligible choices at the current graph. -/
noncomputable def liveProposals (T : Finset Offer) (g : Graph) : Finset Offer :=
  T.filter (Eligible g)

end JSP960.RemovalTerminalLaw

namespace JSP960.BookSingleSurvival.HistoryExpectation

open TerminalInvariants RemovalProcess RemovalTerminalLaw

noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- Average a terminal observable over uniformly chosen eligible triangles.
Starting from the complete graph, one unit of fuel per initial edge
suffices because each deletion removes three distinct edges. -/
def greedyMean (T : Finset Offer) (q : Graph → ℝ) : ℕ → Graph → ℝ
  | 0, g => q g
  | n + 1, g =>
      if (liveProposals T g).Nonempty then
        (∑ t ∈ liveProposals T g, greedyMean T q n (removeOffer g t)) /
          (liveProposals T g).card
      else q g

end

end JSP960.BookSingleSurvival.HistoryExpectation

namespace JSP960.BookPrivateCavity

open TerminalInvariants RemovalProcess

noncomputable section
local instance instDecidableEqOffer_bookPrivateCavityPhysicalComplete : DecidableEq Offer :=
  Classical.decEq _

/-- One edge for every unordered pair of distinct vertices. -/
def physicalCompleteEdges (N : ℕ) : Finset Edge :=
  ((Finset.range N) ×ˢ Finset.range N).filter fun e => e.1 < e.2

/-- The initial graph. -/
def physicalCompleteGraph (N : ℕ) : Graph := (physicalCompleteEdges N).toList

/-- The increasing triples of vertex labels. -/
def physicalCompleteTriple (N : ℕ) : Finset (Fin N × Fin N × Fin N) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

def completeTripleOffer {N : ℕ} (t : {t // t ∈ physicalCompleteTriple N}) : Offer :=
  ⟨t.1.1.val, t.1.2.1.val, t.1.2.2.val,
    (Finset.mem_filter.mp t.2).2.1, (Finset.mem_filter.mp t.2).2.2⟩

/-- Every possible triangle of the initial graph, each included once. -/
def physicalCompleteOffers (N : ℕ) : Finset Offer :=
  (physicalCompleteTriple N).attach.image completeTripleOffer

end

end JSP960.BookPrivateCavity

namespace JSP960.BookJointSurvival

open TerminalInvariants

/-- The edge record for two endpoints. -/
def edge (x y : ℕ) : Edge := (min x y, max x y)

end JSP960.BookJointSurvival

namespace JSP960.CodegreeMomentAssembly

/-- A real-valued event indicator. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- Vertices outside the anchor set and adjacent to all its elements. -/
noncomputable def commonNeighbors {V : Type} [DecidableEq V] (U A : Finset V)
    (edge : V → V → Prop) : Finset V := by
  classical
  exact U.filter (fun y => y ∉ A ∧ ∀ x ∈ A, edge x y)

end JSP960.CodegreeMomentAssembly

namespace JSP960.BookJointSurvival.Timeline

open Filter TerminalInvariants BookPrivateCavity CodegreeMomentAssembly
open BookSingleSurvival.HistoryExpectation

noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- Maximum number of common neighbours over all unordered vertex pairs.
The maximum is zero if there is no pair. -/
def maximumCodegree (U : Finset ℕ) (g : Graph) : ℕ :=
  (U.powersetCard 2).sup (fun A => (commonNeighbors U A (fun x y => edge x y ∈ g)).card)

/-- The asymptotic scale, using natural logarithms. -/
def codegreeScale (n : ℕ) : ℝ := Real.log n / Real.log (Real.log n)

/-- Probability of an error of at least `ε` from two after normalization. -/
def uniformDeletionMaxErrorProbability (ε : ℝ) (n : ℕ) : ℝ :=
  greedyMean (physicalCompleteOffers n)
    (fun G => bit (decide (ε ≤ |(maximumCodegree (Finset.range n) G : ℝ) / codegreeScale n - 2|)))
    (n.choose 2) (physicalCompleteGraph n)

/-- The normalized maximum codegree of the terminal graph converges in
probability to two as the number of vertices tends to infinity. -/
theorem uniformDeletion_max_common_neighbours :
    ∀ ε > (0 : ℝ), Tendsto (uniformDeletionMaxErrorProbability ε) atTop (𝓝 0) := by
  sorry

end

end JSP960.BookJointSurvival.Timeline

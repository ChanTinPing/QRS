module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Whole-graph statistics after uniform random triangle removal

The graph begins as a complete graph. At each step choose a uniformly random
current triangle and remove its edges. Compare the entire terminal graph to
uniform triangle-free graphs with the same degree parities and a fixed number
of edges, with either the true edge-count distribution or arbitrary size weights.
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

end JSP960.CodegreeMomentAssembly

namespace JSP960.BookPrivateCavity.SameM.Reservoir

/-- No triple has all three edges. -/
def triangleFreeBool.{u_2} {V : Type u_2} (G : V → V → Bool) : Prop :=
  ∀ x y z, G x y = true → G x z = true → G y z = true → False

variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

def fullHostSite (A : V → V → Bool) (sym : ∀ x y, A x y = A y x) : Sym2 V → Bool :=
  Sym2.lift ⟨A, sym⟩

noncomputable def allOffDiagonal : Finset (Sym2 V) :=
  Finset.univ.filter fun e => ¬ e.IsDiag

noncomputable def allFullHost (A : V → V → Bool)
    (sym : ∀ x y, A x y = A y x) : Finset (Sym2 V) :=
  (allOffDiagonal : Finset (Sym2 V)).filter fun e => fullHostSite A sym e = true

end JSP960.BookPrivateCavity.SameM.Reservoir

namespace JSP960.BookPrivateCavity.SameM

open Finset Reservoir JSP960.TerminalInvariants JSP960.BookJointSurvival

def graphVertexDeg.{u_3} {W : Type u_3} [Fintype W] (adj : W → W → Bool) (x : W) : ℕ :=
  ∑ y, if adj x y then 1 else 0

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The admissible matrices describe labelled simple, triangle-free graphs
whose degrees all have the specified parity. -/
def StaticParityGraph (k : ℕ) (G : V ⊕ Bool → V ⊕ Bool → Bool) : Prop :=
  (∀ x y, G x y = G y x) ∧ (∀ x, G x x = false) ∧ triangleFreeBool G ∧
    ∀ x, graphVertexDeg G x % 2 = k

abbrev StaticParityGraphType (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :=
  {G : V ⊕ Bool → V ⊕ Bool → Bool // StaticParityGraph k G}

noncomputable instance (k : ℕ) : Fintype (StaticParityGraphType V k) :=
  @Subtype.fintype _ _ (fun _ => Classical.propDecidable _) _

/-- The vertex set has `card V + 2` vertices. The two Boolean labels
participate in the deletion process in exactly the same way as every other label. -/
noncomputable def staticCarrierRelabel (V : Type*) [Fintype V] :
    (V ⊕ Bool) ≃ Fin (Fintype.card V + 2) :=
  (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_sum]))

def distinctCycle (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

instance (a b c d : V) : Decidable (distinctCycle a b c d) := by
  unfold distinctCycle
  infer_instance

end

abbrev NativeStaticCarrier (V : Type*) [Fintype V] [DecidableEq V] :=
  StaticParityGraphType V ((Fintype.card V + 1) % 2)

end JSP960.BookPrivateCavity.SameM

namespace Palomar.TriangleWhole

open scoped Classical
open Filter Finset JSP960.TerminalInvariants JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.HistoryExpectation JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM

noncomputable section

/-- Terminal adjacency is membership of the sorted pair of labels in the edge list. -/
def terminalAdjacency {V : Type*} {N : ℕ} (e : V ≃ Fin N) (g : Graph) (u v : V) : Bool :=
  g.contains (JSP960.BookJointSurvival.edge (e u).val (e v).val)

/-- The number of present off-diagonal unordered pairs, with its finite range. -/
def edgeCount {V : Type*} [Fintype V] [DecidableEq V] (G : NativeStaticCarrier V) :
    Fin (Fintype.card (Sym2 (V ⊕ Bool)) + 1) :=
  ⟨(Reservoir.allFullHost G.1 G.2.1).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

/-- Exactly the edge counts realized by at least one graph in the comparison class. -/
def feasibleSizes (V : Type*) [Fintype V] [DecidableEq V] :
    Finset (Fin (Fintype.card (Sym2 (V ⊕ Bool)) + 1)) :=
  (univ : Finset (NativeStaticCarrier V)).image edgeCount

def edgeCountIndex (V : Type*) [Fintype V] [DecidableEq V]
    (G : NativeStaticCarrier V) : ↥(feasibleSizes V) :=
  ⟨edgeCount G, mem_image_of_mem _ (mem_univ G)⟩

/-- Probability of an individual labelled graph in literal successive uniform deletion. -/
def deletionMass (V : Type*) [Fintype V] [DecidableEq V] (G : NativeStaticCarrier V) : ℝ :=
  let n := Fintype.card V + 2
  greedyMean (physicalCompleteOffers n)
    (fun g => bit (decide (terminalAdjacency (staticCarrierRelabel V) g = G.val)))
    (n.choose 2) (physicalCompleteGraph n)

/-- Number of edges divided by the number of possible edges. -/
def edgeDensity {V : Type*} [Fintype V] [DecidableEq V] (G : NativeStaticCarrier V) : ℝ :=
  ((edgeCount G).val : ℝ) / ((Fintype.card (V ⊕ Bool)).choose 2 : ℝ)

/-- The observed-density centered signed four-cycle sum divided by
`3 * (n.choose 4) * q^5`. An ordered cycle has eight representations.
Lean's division makes the ratio zero when the normalizer vanishes. -/
def centeredC4Ratio {V : Type*} [Fintype V] [DecidableEq V] (G : NativeStaticCarrier V) : ℝ :=
  let q := edgeDensity G
  let A := fun u v => (if G.val u v then (1 : ℝ) else 0) - q
  ((∑ a, ∑ b, ∑ c, ∑ d,
    if distinctCycle a b c d then A a b * A b c * A c d * A d a else 0) / 8) /
    (3 * ((Fintype.card (V ⊕ Bool)).choose 4 : ℝ) * q ^ 5)

/-- Total variation on a finite space, computed from its atom masses. -/
def totalVariation {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

/-- The uniform law on each fiber uses the exact edge count of the graph tested. -/
def fiber (V : Type*) [Fintype V] [DecidableEq V]
    (m : ↥(feasibleSizes V)) : Finset (NativeStaticCarrier V) :=
  univ.filter fun G => edgeCountIndex V G = m

def edgeCountMass (V : Type*) [Fintype V] [DecidableEq V]
    (m : ↥(feasibleSizes V)) : ℝ :=
  ∑ G ∈ fiber V m, deletionMass V G

/-- Draw an edge count according to the supplied weights, then draw
uniformly from the corresponding fiber. -/
def mixtureMass (V : Type*) [Fintype V] [DecidableEq V]
    (w : ↥(feasibleSizes V) → ℝ) (G : NativeStaticCarrier V) : ℝ :=
  w (edgeCountIndex V G) / (fiber V (edgeCountIndex V G)).card

/-- Conditional total variation between successive uniform deletion at size
`m` and the uniform law on the same fiber. Only sizes of positive deletion
probability contribute to probabilities under the observed edge count. -/
def conditionalDistance (V : Type*) [Fintype V] [DecidableEq V]
    (m : ↥(feasibleSizes V)) : ℝ :=
  (∑ G ∈ fiber V m, |deletionMass V G / edgeCountMass V m -
    (1 : ℝ) / (fiber V m).card|) / 2

end

end Palomar.TriangleWhole

namespace Palomar.TriangleWhole

open scoped Classical
open Filter Finset JSP960.BookPrivateCavity.SameM

noncomputable section

/-- The normalized centered four-cycle count converges in probability to eight thirds. -/
theorem centered_four_cycle_limit {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, DecidableEq (W n)] (hInf : Tendsto (fun n => Fintype.card (W n)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n =>
      ∑ G ∈ univ.filter (fun G : NativeStaticCarrier (W n) => ε ≤ |centeredC4Ratio G - 8 / 3|),
        deletionMass (W n) G) atTop (𝓝 0) := by
  sorry

/-- The two full graph laws separate even when the distribution of their
edge count is identical. -/
theorem matched_edge_count_tv_one {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, DecidableEq (W n)] (hInf : Tendsto (fun n => Fintype.card (W n)) atTop atTop) :
    Tendsto (fun n => totalVariation (deletionMass (W n))
      (mixtureMass (W n) (edgeCountMass (W n)))) atTop (𝓝 1) := by
  sorry

/-- The literal terminal law separates from every probability mixture of
uniform laws on the nonempty parity-constrained exact-edge-count fibers. -/
theorem arbitrary_mixture_tv_one {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, DecidableEq (W n)] (hInf : Tendsto (fun n => Fintype.card (W n)) atTop atTop)
    (w : ∀ n, ↥(feasibleSizes (W n)) → ℝ)
    (hw : ∀ n m, 0 ≤ w n m) (hW : ∀ n, ∑ m, w n m = 1) :
    Tendsto (fun n => totalVariation (deletionMass (W n)) (mixtureMass (W n) (w n)))
      atTop (𝓝 1) := by
  sorry

/-- Given the observed terminal edge count, the conditional distance from
the uniform graph on that fiber converges in probability to one. -/
theorem conditional_tv_one {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    (hInf : Tendsto (fun n => Fintype.card (W n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n =>
      ∑ m ∈ univ.filter (fun m => conditionalDistance (W n) m ≤ 1 - ε),
        edgeCountMass (W n) m) atTop (𝓝 0) := by
  sorry

end

end Palomar.TriangleWhole

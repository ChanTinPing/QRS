module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Query–Response Systems

One comparison covers finite response tables, preservation of posterior
moments, Gram matrix tests and a uniform error bound for binary trees.
The final part comes from the paper's verification supplement.

## Finite responses, record changes and selection

The mass of a record and its hidden answer is retained until the last step.
A response accepts nonnegative inputs and is additive in one slot at a time.
We ask when a coarse experiment can replace the original one for every such
response. Testing a single output is enough. Positive total output mass is
required only for the posterior interpretation.

The first seven statements concern §§1–3 of *Query–Response Systems*. Products describe
the chosen experiment. Dependent readings can be one joint slot, but a
product of their separate marginals need not give their joint mass.
-/


noncomputable section FiniteResponses
open scoped NNReal BigOperators
open Finset Function
namespace Response.QRS

/-- A vector of nonnegative masses, with no normalization requirement. -/
abbrev Mass (A : Type*) := A → ℝ≥0

/-- One output vector for every completed tuple of answers. -/
abbrev Table {J : Type*} (A : J → Type*) (B : Type*) := (∀ j, A j) → Mass B

section Representation
variable {J : Type*} {A : J → Type*} {B : Type*}

/-- Splitting a mass in any one slot splits the output additively. -/
def MergeLaw [DecidableEq J] (T : ((j : J) → Mass (A j)) → Mass B) : Prop :=
  ∀ x j u v, T (update x j (u + v)) = T (update x j u) + T (update x j v)

variable [Fintype J] [∀ j, Fintype (A j)] [DecidableEq J]

/-- Evaluate a table on the product of the input masses. -/
def evalTable (K : Table A B) (x : (j : J) → Mass (A j)) : Mass B :=
  fun b => ∑ a : (∀ j, A j), (∏ j, x j (a j)) * K a b

/-- §1. The merge law alone gives a unique table, even with no slots.
The output alphabet need not be finite here. -/
theorem merge_iff_unique_table (T : ((j : J) → Mass (A j)) → Mass B) :
    MergeLaw T ↔ ∃! K : Table A B, T = evalTable K := by
  sorry

variable [Fintype B]

/-- Total retained mass. -/
def massTotal (x : Mass B) : ℝ≥0 := ∑ b, x b

/-- Normalize a positive branch. A zero branch has zero weight below. -/
def normalizeMass (x : Mass B) : Mass B := fun b => x b / massTotal x

/-- A common strictly positive bound on all column masses. -/
def realizationCap (K : Table A B) : ℝ≥0 :=
  1 + ∑ a : (∀ j, A j), massTotal (K a)

/-- A random output, with an extra outcome for rejection. -/
def realizeColumn (K : Table A B) (a : ∀ j, A j) : Mass (Option B)
  | none => 1 - massTotal (K a) / realizationCap K
  | some b => K a b / realizationCap K

/-- §1. The distribution including rejection has total mass one. -/
theorem realizeColumn_total (K : Table A B) (a : ∀ j, A j) :
    massTotal (realizeColumn K a) = 1 := by
  sorry

/-- §1. Restoring the common factor recovers every output coordinate. -/
theorem realize_weighted (K : Table A B) (x : (j : J) → Mass (A j)) (b : B) :
    realizationCap K * (∑ a : (∀ j, A j), (∏ j, x j (a j)) * realizeColumn K a (some b)) =
      evalTable K x b := by
  sorry

end Representation

/-- One input mass vector for each slot. -/
abbrev Input {ι : Type} (A : ι → Type) := ∀ j, Mass (A j)

section Records
variable {ι : Type} [DecidableEq ι] [Fintype ι] {A : ι → Type} {B : Type}
  {F G : ι → Type} [∀ i, Fintype (F i)] {T : Input A → B → ℝ≥0}

/-- At each slot, the joint masses of records and answers. -/
abbrev Record (F A : ι → Type) := ∀ i, F i → A i → ℝ≥0

/-- Output mass at a specified record tuple. -/
def respond (T : Input A → B → ℝ≥0) (p : Record F A) (a : ∀ i, F i) :=
  T (fun i => p i (a i))

/-- Mix the fine records with a separate nonnegative kernel in each slot. -/
def reduce (p : Record F A) (g : ∀ i, F i → G i → ℝ≥0) : Record G A :=
  fun i b => ∑ a, g i a b • p i a

/-- Product weight for routing a fine tuple to a coarse tuple. -/
def route (g : ∀ i, F i → G i → ℝ≥0) (a : ∀ i, F i) (b : ∀ i, G i) :=
  ∏ i, g i (a i) (b i)

/-- Mass of the completed tuple in the product experiment. -/
def joint (p : Record F A) (x : ∀ i, F i) (a : ∀ i, A i) :=
  ∏ i, p i (x i) (a i)

/-- §2. Testing all scalar merging responses is equivalent to matching
the joint masses for every completed tuple. -/
theorem universal [∀ i, Fintype (A i)] (p : Record F A) (q : Record G A)
    (w : (∀ i, F i) → ℝ≥0) (b : ∀ i, G i) :
    (∀ T : Input A → Unit → ℝ≥0, MergeLaw T →
      respond T q b = ∑ x, w x • respond T p x) ↔
    (∀ a, joint q b a = ∑ x, w x * joint p x a) := by
  sorry

/-- §2. The joint-mass condition suffices for vector responses of any size. -/
theorem MergeLaw.joint_transport [∀ i, Fintype (A i)] (h : MergeLaw T)
    (p : Record F A) (q : Record G A) (w : (∀ i, F i) → ℝ≥0) (b : ∀ i, G i)
    (hw : ∀ a, joint q b a = ∑ x, w x * joint p x a) :
    respond T q b = ∑ x, w x • respond T p x := by
  sorry

/-- §2. Independent record changes commute with every merging response.
Their weights need not sum to one. -/
theorem MergeLaw.transport (h : MergeLaw T) (p : Record F A)
    (g : ∀ i, F i → G i → ℝ≥0) (b : ∀ i, G i) :
    respond T (reduce p g) b =
      ∑ a : ∀ i, F i, route g a b • respond T p a := by
  sorry

end Records

section Conditioning
variable {B X : Type} [Fintype B] [Fintype X]

/-- The selected weight of a fine record, including its surviving mass. -/
def weights (w : X → ℝ≥0) (y : X → B → ℝ≥0) (q : B → ℝ≥0) (x : X) :=
  w x * massTotal (y x) / massTotal q

/-- §3. Given the output mass identity and a positive coarse mass, the
selected weights sum to one and average fine posteriors to the coarse one. -/
theorem calibrated {w : X → ℝ≥0} {y : X → B → ℝ≥0} {q : B → ℝ≥0}
    (h : q = ∑ x, w x • y x) (hq : massTotal q ≠ 0) :
    (∑ x, weights w y q x) = 1 ∧
    ∀ b, (∑ x, weights w y q x * normalizeMass (y x) b) = normalizeMass q b := by
  sorry

end Conditioning
end Response.QRS
end FiniteResponses

/-!
## Exact posterior-moment preservation under selection

A finite table converts input letters into nonnegative answer masses.
Independent reports give posterior probability vectors at the slots.
The experiment selects a report tuple with weight equal to its fee, then
draws a word by sampling from its updated posterior repeatedly. The row
criterion detects whether fixed-prior moment matching survives that update.
A second characterization asks which positive retention weights preserve
the same order of output moments across arbitrary finite experiments.
-/

noncomputable section PosteriorMoments
open Finset
open scoped Classical NNReal

namespace Response.ER.Probe

variable {X : Type} [Fintype X]
structure Law (X : Type) [Fintype X] where
  w : X → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

def avg (μ : Law X) (f : X → ℝ) := ∑ x, μ.w x * f x

end Response.ER.Probe

open Response.ER.Probe (Law avg)
namespace Response.QRS

abbrev Posterior (ι : Type) [Fintype ι] :=
  {p : ι→ℝ // (∀ i,0≤p i) ∧ (∑ i,p i)=1}

variable {ι κ A B : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B]

/-- These are the ordered completion probabilities, rather than only
the marginal powers of each letter. -/
def FiniteMomentMatch (k : ℕ) (μ : Law A) (ν : Law B) (p : A→Posterior ι) (q : B→Posterior ι) : Prop :=
  ∀ r≤k,∀ w : Fin r→ι,
    avg μ (fun x=>∏ j,(p x).val (w j))=avg ν (fun x=>∏ j,(q x).val (w j))

def FinitePrior (μ : Law A) (p : A→Posterior ι) (q : Posterior ι) : Prop :=
  ∀ i,avg μ (fun x=>(p x).val i)=q.val i

def form (v x : ι→ℝ) : ℝ := ∑ i,v i*x i

/-- The real array form of one-slot WT, obtained by coercion from
nonnegative pure masses. Its entries are column responses. -/
structure MomentWT (ι κ : Type) where
  coef : κ→ι→ℝ
  nonneg : ∀ o i,0≤coef o i

def MomentWT.column (K : MomentWT ι κ) (i : ι) : ℝ := ∑ o,K.coef o i

def MomentWT.out (K : MomentWT ι κ) (p : ι→ℝ) (o : κ) : ℝ := form (K.coef o) p

def MomentWT.mass (K : MomentWT ι κ) (p : ι→ℝ) : ℝ := form K.column p

def MomentWT.constantMassAt (K : MomentWT ι κ) (q : Posterior ι) : Prop :=
  ∀ p : Posterior ι,K.mass p.val=K.mass q.val

def MomentWT.constantPosteriorAt (K : MomentWT ι κ) (q : Posterior ι) : Prop :=
  ∀ (p : Posterior ι) (o : κ),K.out p.val o*K.mass q.val=K.out q.val o*K.mass p.val

/-- Ordered output moments at an old finite record law, with the actual
likelihood in the numerator. This convention includes the empty tuple
and zero-mass records. -/
noncomputable def MomentWT.outputMoment {r : ℕ} (K : MomentWT ι κ)
    (μ : Law A) (p : A→Posterior ι) (w : Fin r→κ) : ℝ :=
  avg μ (fun x=>K.mass (p x).val*(∏ j,K.out (p x).val (w j)/K.mass (p x).val))/
    avg μ (fun x=>K.mass (p x).val)

noncomputable def MomentWT.paidSquare (K : MomentWT ι κ) (p : Posterior ι) (o : κ) : ℝ :=
  (K.out p.val o)^2/K.mass p.val

/-- Universal preservation through order k at a fixed prior. Only comparing
laws on the same finite report alphabet is enough to detect failure. -/
def MomentWT.closesAt (K : MomentWT ι κ) (q : Posterior ι) (k : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] (μ ν : Law X) (p p' : X→Posterior ι),
    FinitePrior μ p q→FinitePrior ν p' q→FiniteMomentMatch k μ ν p p'→
    ∀ r≤k,∀ w : Fin r→κ,K.outputMoment μ p w=K.outputMoment ν p' w

/-- At a fixed full-support prior, a nonzero one-slot table preserves
moments through order k precisely if the fee is constant or the selected
posterior is constant wherever the fee is positive. -/
theorem MomentWT.closesAt_iff (K : MomentWT ι κ) (q : Posterior ι)
    (hq : ∀ i,0<q.val i) (hK : ∃ o i,0<K.coef o i) {k : ℕ} (hk : 2≤k) :
    K.closesAt q k ↔ K.constantMassAt q ∨ K.constantPosteriorAt q := by
  sorry

/-- Otherwise two finite experiments with the same prior and matched input
moments differ on an output word that repeats a single letter twice. -/
theorem MomentWT.exists_finite_separation (K : MomentWT ι κ) (q : Posterior ι)
    (hq : ∀ i,0<q.val i) (hK : ∃ o i,0<K.coef o i) {k : ℕ} (hk : 1≤k)
    (hS : ¬ K.constantMassAt q) (hT : ¬ K.constantPosteriorAt q) :
    ∃ (μ ν : Law (Option (Fin (k+2)))) (p : Option (Fin (k+2))→Posterior ι),
      FinitePrior μ p q ∧ FinitePrior ν p q ∧ FiniteMomentMatch k μ ν p p ∧
        ∃ o,K.outputMoment μ p (fun _ : Fin 2=>o)≠K.outputMoment ν p (fun _ : Fin 2=>o) := by
  sorry

namespace MomentWT
variable {k : ℕ} {K : MomentWT ι κ} {w : Posterior ι → ℝ}
/-- Selected law of an ordered tuple, allowing an arbitrary selection
weight on a single source record. -/
def selectedWord (K : MomentWT ι κ) (w : Posterior ι → ℝ)
    (μ : Law A) (p : A → Posterior ι) (u : Fin k → κ) : ℝ :=
  avg μ (fun a => w (p a) * ∏ i, K.out (p a).val (u i) / K.mass (p a).val) /
    avg μ (fun a => w (p a))

/-- Tests range over arbitrary finite laws, even with different lists of
possible posteriors. Only degree k words are required at the output. -/
def PreservesOrder (K : MomentWT ι κ) (w : Posterior ι → ℝ) (k : ℕ) : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (μ : Law A) (ν : Law B)
    (p : A → Posterior ι) (q : B → Posterior ι), FiniteMomentMatch k μ ν p q →
    ∀ u : Fin k → κ, K.selectedWord w μ p u = K.selectedWord w ν q u

/-- For a nonconstant selected posterior, the unique positive retention
weight up to a constant factor is the fee raised to the word order.
The tests quantify over all finite input experiments on the closed simplex. -/
theorem preservesOrder_iff (hk : 0 < k)
    (hs : ∀ p : Posterior ι, 0 < K.mass p.val) (hw : ∀ p, 0 < w p)
    (hne : ∃ (p q : Posterior ι) (o : κ),
      K.out p.val o / K.mass p.val ≠ K.out q.val o / K.mass q.val) :
    K.PreservesOrder w k ↔ ∃ c : ℝ, 0 < c ∧ ∀ p, w p = c * K.mass p.val ^ k := by
  sorry

end MomentWT
end Response.QRS

namespace Response.QRS.Separated

section
variable {ι κ V : Type} [Fintype ι] [Fintype κ] [Fintype V]

/-- The fee is paid once for the sampled record and background.
The payoff is the probability that the two output draws agree. -/
def agreement {X : Type} [Fintype X] (K : V → MomentWT ι κ) (η : Law V)
    (μ : Law X) (p : X → Posterior ι) : ℝ :=
  (avg η fun v => ∑ o, avg μ (fun x => (K v).paidSquare (p x) o)) /
  (avg η fun v => avg μ (fun x => (K v).mass (p x).val))

end

variable {J κ : Type} {A X : J → Type} [Fintype J] [∀ j, Fintype (A j)]
  [∀ j, Fintype (X j)] [Fintype κ]
def independent (μ : ∀ j, Law (X j)) : Law (∀ j, X j) where
  w x := ∏ j, (μ j).w (x j)
  nonneg x := prod_nonneg fun j _ => (μ j).nonneg (x j)
  total := by
    rw [←Fintype.prod_sum (fun j x => (μ j).w x)]
    simp only [Law.total,prod_const_one]

abbrev Inputs (A : J → Type) [∀ j, Fintype (A j)] := ∀ j, Posterior (A j)
def Full (p : Inputs A) : Prop := ∀ j a, 0 < (p j).val a

def value (K : Table A κ) (p : Inputs A) (b : κ) : ℝ :=
  ∑ a : (∀ j, A j), (∏ j, (p j).val (a j)) * (K a b:ℝ)

def total (K : Table A κ) (p : Inputs A) : ℝ := ∑ b, value K p b

def Live (K : Table A κ) : Prop := ∃ a b, 0 < K a b

section
variable {ι : Type} [Fintype ι]
def point (a : ι) : Posterior ι :=
  ⟨fun i => if i=a then 1 else 0, fun i => by dsimp only; split <;> simp, by simp⟩

end

omit [Fintype κ] in
lemma value_nonneg (K : Table A κ) (p : Inputs A) (b : κ) :
    0 ≤ value K p b :=
  sum_nonneg fun a _ => mul_nonneg (prod_nonneg fun j _ =>
    (p j).property.1 (a j)) (K a b).coe_nonneg

def freeze (K : Table A κ) (j : J) (p : Inputs A) : MomentWT (A j) κ where
  coef o i := value K (Function.update p j (point i)) o
  nonneg _ _ := value_nonneg _ _ _

abbrev Trial (J : Type) := J → Bool

def backgrounds (K : Table A κ) (j : J) (z : ∀ l, Bool → Posterior (A l))
    (x : Trial J) := freeze K j (fun l => z l (x l))

/-- A minimal obstruction test. The selected input uses a common
candidate record set for both experiments. Other inputs independently
use just two reports with their specified priors. The j-coordinate of
the background is a dummy: it gets overwritten in every evaluation. -/
def Tests (K : Table A κ) (q : Inputs A) (j : J) (k : ℕ) : Prop :=
  ∀ (μ : J → Law Bool) (z : ∀ l, Bool → Posterior (A l)),
    (∀ l, FinitePrior (μ l) (z l) (q l)) → (∀ l b a, 0 < (z l b).val a) →
    ∀ (u v : Law (Option (Fin (2*(k+2)+1)))) (p : Option (Fin (2*(k+2)+1)) → Posterior (A j)),
      FinitePrior u p (q j) → FinitePrior v p (q j) → FiniteMomentMatch k u v p p →
      (∀ x a, 0 < (p x).val a) →
      agreement (backgrounds K j z) (independent μ) u p =
        agreement (backgrounds K j z) (independent μ) v p

/-- Mark a slot if changing only its pure input can change the row sum, including a change to or from zero. -/
def Marked (K : Table A κ) (j : J) : Prop :=
  ∃ (a : ∀ j,A j) (i : A j), massTotal (K (Function.update a j i)) ≠ massTotal (K a)

/-- Check the row sums on *all* rows when computing Marked.
For the output compare only positive rows in each fiber. -/
def Rows (K : Table A κ) : Prop :=
  ∀ (a a' : ∀ j, A j), 0 < massTotal (K a) → 0 < massTotal (K a') →
    (∀ j, ¬ Marked K j → a j = a' j) → ∀ b,
      K a b * massTotal (K a') = K a' b * massTotal (K a)

/-- No relabeling or prior regrouping. Evaluate K on the actual independent
records, pay once and take r conditionally independent answers. -/
def weighted (K : Table A κ) (μ : ∀ j, Law (X j))
    (p : ∀ j, X j → Posterior (A j)) {r : ℕ} (w : Fin r → κ) : ℝ :=
  let x := fun a : (∀ j, X j) => fun j => p j (a j)
  (avg (independent μ) fun a => total K (x a) *
    ∏ l, value K (x a) (w l) / total K (x a)) /
  (avg (independent μ) fun a => total K (x a))

/-- Cross-products of positive rows characterize the restricted two-draw tests at one fixed full-support product prior. -/
theorem rows_iff {K : Table A κ} (hK : Live K) {q : Inputs A} (hq : Full q)
    {k : ℕ} (hk : 2 ≤ k) : Rows K ↔ ∀ j, Tests K q j k := by
  sorry

/-- A single pair of rows with unequal cross-products produces a test failure at every finite order. -/
theorem conflict {K : Table A κ} {q : Inputs A} (hq : Full q)
    (a a' : ∀ j, A j) (he : ∀ j, ¬ Marked K j → a j = a' j) (b : κ)
    (hne : K a b * massTotal (K a') ≠ K a' b * massTotal (K a)) (k : ℕ) :
    ∃ j, ¬Tests K q j k := by
  sorry

/-- Two bits. Keep matching letters and return their common value. -/
def equalBits : Table (fun _ : Bool => Bool) Bool :=
  fun x b => if x false = b ∧ x true = b then 1 else 0

/-- Keeping matching bits and returning their common value fails the test
at every full-support choice of priors and every finite order. -/
theorem equalBits_fails {q : Inputs (fun _ : Bool => Bool)} (hq : Full q) (k : ℕ) :
    ∃ j, ¬Tests equalBits q j k := by
  sorry

end Response.QRS.Separated

namespace Response.QRS.Separated

variable {J κ : Type} {A X Y : J → Type} [Fintype J] [∀ j, Fintype (A j)]
  [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)] [Fintype κ]

/-- If the row test passes and the experiment has positive mean fee,
all independent matched experiments have the same whole-table word
probabilities through the input moment order. -/
theorem rows_all_words {K : Table A κ} (h : Rows K) (hK : Live K)
    {μ : ∀ j, Law (X j)} {ν : ∀ j, Law (Y j)}
    {p : ∀ j, X j → Posterior (A j)} {q : ∀ j, Y j → Posterior (A j)}
    (hs : 0 < avg (independent μ) fun a => total K (fun j => p j (a j)))
    (ht : 0 < avg (independent ν) fun a => total K (fun j => q j (a j)))
    {k r : ℕ} (hh : ∀ j, FiniteMomentMatch k (μ j) (ν j) (p j) (q j))
    (hr : r ≤ k) (w : Fin r → κ) :
    weighted K μ p w = weighted K ν q w
 := by
  sorry

end Response.QRS.Separated
end PosteriorMoments

/-!
## Gram comparison for a common linear insertion

A linear map sends input mass columns to output mass columns. Symmetric
compatibility matrices define logarithmic energies on centered lists
and selected likelihood energies on calibrated lists. Two positive
semidefinite tests certify nonexpansion. With a terminal guard and the
stated nondegeneracy hypotheses, a bounded comparison on finite
experiments also forces the matrix order.
-/

noncomputable section GramComparison
open Finset Matrix Real Filter Topology
open scoped Topology
namespace Response.QRS.Gram

/-- The likelihood term, extended at zero by Lean's real logarithm convention. -/
def entropy (x : ℝ) := x * Real.log x

variable {X ι : Type} [Fintype ι]

def cross (K : X → X → ℝ) (c : ι → ℝ) (x y : ι → X) :=
  ∑ i, ∑ j, c i * c j * K (x i) (y j)

def energy (K : X → X → ℝ) (c : ι → ℝ) (x : ι → X) := cross K c x x

section
variable {X : Type}

/-- Cost for any real compatibility t. Lean uses Real.log 0 = 0 and
Real.log t = Real.log |t| for t < 0. Thus zero costs zero and a negative
compatibility has the same cost as its absolute value. -/
def logCost (b : X → X → ℝ) (x y : X) := -Real.log (b x y)
end

section
variable {I : Type} [Fintype I]

/-- The bilinear compatibility of two signed real columns. -/
def form (A : Matrix I I ℝ) (p q : I → ℝ) := p ⬝ᵥ (A *ᵥ q)

variable {B : Matrix I I ℝ}

/-- A symmetric matrix with a unit anchor has a positive semidefinite
residual precisely when it is nonpositive on the anchor's orthogonal
hyperplane, for orthogonality in the matrix's bilinear form. -/
theorem anchor_iff {e : I → ℝ} (sym : B.IsSymm) (unit : form B e e = 1) :
    (vecMulVec (B *ᵥ e) (B *ᵥ e) - B).PosSemidef ↔
      ∀ z, form B z e = 0 → form B z z ≤ 0 := by
  sorry
end

section
variable {X ι I J : Type} [Fintype ι] [Fintype I] [Fintype J]
variable {A B : Matrix I I ℝ} {C : Matrix J J ℝ} {M : Matrix J I ℝ} {r : ℝ}

def retained (M : Matrix J I ℝ) (p : I → ℝ) := ∑ j, (M *ᵥ p) j

def update (M : Matrix J I ℝ) (p : I → ℝ) :=
  (retained M p)⁻¹ • (M *ᵥ p)

def likelihoodCost (A : Matrix I I ℝ) (g : ι → X) (p : ι → I → ℝ) (x : X → I → ℝ)
    (i j : ι) := entropy (form A (p i) (p j) / form A (x (g i)) (x (g j)))

/-- The two matrix tests imply nonexpansion of the raw energy on finite
signed lists with zero total coefficient and the stated positive diagonals
and orientations. -/
theorem raw_response (pull : Mᵀ * C * M = r • B) (hr : 0 < r)
    (e : I → ℝ) (out : (vecMulVec (B *ᵥ e) (B *ᵥ e) - B).PosSemidef)
    (loss : (B-A).PosSemidef) (p : ι → I → ℝ)
    (hs : ∀ i, 0 < form B (p i) e)
    (hp : ∀ i, 0 < form A (p i) (p i)) {c : ι → ℝ} (hc : ∑ i, c i = 0) :
    energy (logCost (form C)) c (fun i => M *ᵥ p i) ≤ energy (logCost (form A)) c p := by
  sorry

/-- Conditional selection multiplies each weight by its relative retained
mass. The new weights form a probability law with the updated prior as mean. -/
theorem response_balance (m : ∀ j k, 0 ≤ M j k)
    (p : ι → I → ℝ) (x : I → ℝ) (w : ι → ℝ)
    (pp : ∀ i k, 0 ≤ p i k) (hw : ∀ i, 0 ≤ w i) (cal : ∀ k, ∑ i, w i * p i k = x k)
    (hx : 0 < retained M x) :
    let d := fun i => w i * (retained M (p i) / retained M x)
    (∀ i, 0 ≤ d i) ∧ (∑ i, d i) = 1 ∧ ∀ j, ∑ i, d i * update M (p i) j = update M x j := by
  sorry

/-- For calibrated lists with nonnegative prior and posterior columns,
the selected output energy is nonnegative and no larger than the input
energy. Reweighting takes place separately within each prior label. -/
theorem response_energy (pull : Mᵀ * C * M = r • B) (hr : 0 < r)
    (m : ∀ j k, 0 ≤ M j k) (e : I → ℝ)
    (out : (vecMulVec (B *ᵥ e) (B *ᵥ e) - B).PosSemidef)
    (loss : (B-A).PosSemidef)
    (g : ι → X) (p : ι → I → ℝ) (x : X → I → ℝ) (c : ι → ℝ)
    (pp : ∀ i k, 0 ≤ p i k) (xx : ∀ y k, 0 ≤ x y k)
    (cal : ∀ k, ∀ F : X → ℝ, ∑ i, c i * p i k * F (g i) = 0)
    (hp : ∀ i, 0 ≤ form A (p i) (p i)) (hx : ∀ y, 0 < form A (x y) (x y)) :
    let E := energy (likelihoodCost C g (update M ∘ p) (update M ∘ x))
      (fun i => c i * (retained M (p i) / retained M (x (g i)))) id
    0 ≤ E ∧ E ≤ energy (likelihoodCost A g p x) c id := by
  sorry
end

section
variable {I J : Type} [Fintype I] [Fintype J]

/-- One local certificate in unnormalized units. -/
structure Step (A : Matrix I I ℝ) (B : Matrix J J ℝ) (M : Matrix J I ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  order : (Mᵀ * B * M - r • A).PosSemidef

/-- One geometric check on the final space only. -/
def Guard (B : Matrix J J ℝ) (s : J → ℝ) := (vecMulVec s s - B).PosSemidef
end

namespace Scale
variable {I J : Type} [Fintype I] [Fintype J]
variable {A P : Matrix I I ℝ} {C : Matrix J J ℝ} {r : ℝ}

def q (A : Matrix I I ℝ) (z : I → ℝ) : ℝ := z ⬝ᵥ (A *ᵥ z)

def mixed (A : Matrix I I ℝ) (y z : I → ℝ) : ℝ :=
  y ⬝ᵥ (A *ᵥ z) + z ⬝ᵥ (A *ᵥ y)

/-- For symmetric matrices, a positive scale exists exactly when the
output pullback is nonnegative on the input nonnegative cone, provided
the input has a positive direction and the pullback a negative one. -/
theorem step_iff (M : Matrix J I ℝ) (a : A.IsHermitian) (c : C.IsHermitian)
    (ha : ∃ z, 0 < q A z) (hp : ∃ z, q (Mᵀ*C*M) z < 0) :
    (∃ r, Step A C M r) ↔ (∀ z, 0 ≤ q A z → 0 ≤ q (Mᵀ*C*M) z) := by
  sorry

end Scale

namespace Probe
open Scale

variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
variable {A P : Matrix I I ℝ} {C : Matrix J J ℝ} {M : Matrix J I ℝ}
variable {x v : I → ℝ} {s : J → ℝ} {u c : ι → ℝ}

def alpha (A : Matrix I I ℝ) (x y : I → ℝ) := mixed A y x / (2*q A x)

def point (x v : I → ℝ) (t : ℝ) := x+t • v

/-- Each direction may choose its own constant. Within that direction,
test all centered finite lists but only arbitrarily near x. -/
def LocalRaw (A : Matrix I I ℝ) (C : Matrix J J ℝ) (M : Matrix J I ℝ) (x : I → ℝ) : Prop :=
  ∀ v, alpha A x v = 0 → ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] (u c : ι → ℝ),
    (∑ i, c i) = 0 → ∀ᶠ z in 𝓝[≠] (0:ℝ),
      energy (logCost (form C)) c (fun i => M *ᵥ point x v (u i*z)) ≤
      K * energy (logCost (form A)) c (fun i => point x v (u i*z))

/-- Global comparison on strictly positive input columns with positive
input diagonals and positive terminal orientation. No pairwise positivity
assumption is imposed. Both energies use the total real logarithm in
logCost, with log 0 = 0 and log t = log |t| for negative t. -/
def Raw (A : Matrix I I ℝ) (C : Matrix J J ℝ) (M : Matrix J I ℝ) (s : J → ℝ) (K : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → I → ℝ) (c : ι → ℝ), (∑ i, c i) = 0 →
    (∀ i j, 0 < p i j) → (∀ i, 0 < form A (p i) (p i)) →
    (∀ i, 0 < (M *ᵥ p i) ⬝ᵥ s) →
    energy (logCost (form C)) c (fun i => M *ᵥ p i) ≤ K * energy (logCost (form A)) c p

/-- A finite amplification bound on all admissible raw lists is equivalent
to a positive matrix comparison scale, under the terminal guard and the
positive base-point and negative pullback hypotheses. The quantified lists
use Raw's total logarithm convention, including nonpositive pairings. -/
theorem raw_iff_step (a : A.IsHermitian) (k : C.IsHermitian) (g : Guard C s)
    (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x) (pn : ∃ z, q (Mᵀ*C*M) z < 0)
    (hs : 0 < (M *ᵥ x) ⬝ᵥ s) (xp : ∀ j, 0 < x j) :
    (∃ K, Raw A C M s K) ↔ ∃ r, Step A C M r := by
  sorry

/-- Even a bound allowed to vary by line near the base point yields
global nonexpansion on the stated endpoint domain. -/
theorem LocalRaw.contracts (a : A.IsHermitian) (k : C.IsHermitian) (g : Guard C s)
    (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x) (pn : ∃ z, q (Mᵀ*C*M) z < 0)
    (L : LocalRaw A C M x) (p : ι → I → ℝ) (hs : ∀ i, 0 < (M *ᵥ p i) ⬝ᵥ s)
    (hp : ∀ i, 0 < form A (p i) (p i)) (hc : ∑ i, c i = 0) :
    energy (logCost (form C)) c (fun i => M *ᵥ p i) ≤ energy (logCost (form A)) c p := by
  sorry

def price (A : Matrix I I ℝ) (x : I → ℝ) (p : ι → I → ℝ) (c : ι → ℝ) :=
  ∑ i, ∑ j, c i * c j * entropy (form A (p i) (p j) / q A x)

def weights (M : Matrix J I ℝ) (x : I → ℝ) (p : ι → I → ℝ) (c : ι → ℝ) :=
  fun i => c i * (retained M (p i) / retained M x)

def law (x : I → ℝ) : Prop := (∀ k, 0 < x k) ∧ ∑ k, x k = 1

def experiment (x : I → ℝ) (p : ι → I → ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, law (p i)) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ k, ∑ i, w i * p i k = x k

/-- Bounded comparison of pairs of calibrated finite experiments at one common positive prior. -/
def Trials (A : Matrix I I ℝ) (C : Matrix J J ℝ) (M : Matrix J I ℝ) (x : I → ℝ)
    (K : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → I → ℝ) (w₀ w₁ : ι → ℝ),
    experiment x p w₀ → experiment x p w₁ →
    price C (update M x) (update M ∘ p) (weights M x p (w₁-w₀)) ≤
      K * price A x p (w₁-w₀)

/-- Under the stated nondegeneracy and positivity hypotheses a bounded
comparison for every finite calibrated experiment pair at one fixed prior
is equivalent to a positive matrix comparison scale. -/
theorem trials_iff_step (a : A.IsHermitian) (k : C.IsHermitian) (g : Guard C s)
    (mm : ∀ j i, 0 ≤ M j i) (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x)
    (pn : ∃ z, q (Mᵀ*C*M) z < 0) (xp : law x) (ha : ∀ y, law y → 0 ≤ q A y) :
    (∃ K, Trials A C M x K) ↔ ∃ r, Step A C M r := by
  sorry

end Probe
end Response.QRS.Gram
end GramComparison

/-!
## Uniform compression on finite binary trees

A message is a finite experiment on a hidden bit. A binary gate takes
independent inputs. Its joint output masses are normalized by one common
factor across record pairs. At the root we select one record, then draw
several independent posterior samples conditional on that same record.

Given an accuracy parameter and a maximum number of draws, one compression
rule works after every leaf and gate on every valid tree. It preserves the
prior exactly and its total variation error grows at most linearly with the
number of nodes. Only existence is asserted.
-/


noncomputable section TreeCompression
open scoped NNReal Classical
open Finset
namespace Response.QRS

namespace PaidPath
variable {A B C X : Type}

/-- Pay for one record, then draw all coordinates from its posterior. -/
def paid [Fintype B] (r : ℕ) (v : Mass B) (u : Fin r → B) : ℝ≥0 :=
  massTotal v * ∏ i, normalizeMass v (u i)

/-- Reweight all output records with a single common normalizer. -/
def selected [Fintype X] [Fintype A] (p : X → Mass A) : X → Mass A :=
  fun i => (massTotal (∑ a, p a))⁻¹ • p i

/-- The gate acts on the product of the two input masses. -/
def combine [Fintype A] [Fintype B] (K : A → B → Mass C) (p : Mass A) (q : Mass B) : Mass C :=
  fun c => ∑ i, ∑ j, p i * q j * K i j c

/-- A message includes its finite record set and all joint masses. -/
structure Msg (A : Type) where
  record : Type
  [finite : Fintype record]
  joint : record → Mass A

attribute [instance] Msg.finite

/-- Nonnegative output weights indexed by the two input answers. -/
abbrev Gate (A : Type) := A → A → Mass A

/-- Marginal mass of each answer after forgetting the record. -/
def Msg.prior (p : Msg A) : Mass A := ∑ i, p.joint i

/-- Unnormalized output on pairs of child records. -/
def Msg.raw [Fintype A] (K : Gate A) (p q : Msg A) : Msg A where
  record := p.record × q.record
  joint a := combine K (p.joint a.1) (q.joint a.2)

/-- Output after selection. -/
def Msg.join [Fintype A] (K : Gate A) (p q : Msg A) : Msg A where
  record := p.record × q.record
  joint := selected (Msg.raw K p q).joint

variable [Fintype A]

/-- A finite tree with messages at the leaves and a gate at every fork. -/
inductive Tree (A : Type) where
  | leaf (p : Msg A)
  | fork (K : Gate A) (left right : Tree A)

namespace Tree

/-- Count both leaves and internal nodes. -/
def size : Tree A → ℕ
  | leaf _ => 1
  | fork _ l t => l.size + t.size + 1

/-- Exact output with all intermediate records kept. -/
def eval : Tree A → Msg A
  | leaf p => p
  | fork K l t => Msg.join K l.eval t.eval

/-- Apply the same compressor after every leaf and every internal gate. -/
def approx (compress : Msg A → Msg A) : Tree A → Msg A
  | leaf p => compress p
  | fork K l t => compress (Msg.join K (l.approx compress) (t.approx compress))

/-- Exact leaves have total mass one. Each exact gate has positive
retained mass, with no uniform lower bound required. -/
def Valid : Tree A → Prop
  | leaf p => massTotal p.prior = 1
  | fork K l t => l.Valid ∧ t.Valid ∧
      0 < massTotal (combine K l.eval.prior t.eval.prior)

end Tree

namespace Dyadic

/-- For all finite trees the record bound holds at every subtree. For
every valid tree the exact and compressed priors coincide. The half-L¹
distance of the two ordered readout laws is at most the number of nodes
times 2⁻ᵈ, simultaneously for one through R+1 draws. -/
theorem tuned_compressor (d R : ℕ) :
    ∃ C : Msg Bool → Msg Bool,
      (∀ t : Tree Bool, Fintype.card (t.approx C).record ≤
        2 * (d+3) * (4 * (R+d+1) + 2) + 1) ∧
      ∀ (t : Tree Bool), t.Valid →
        (t.approx C).prior = t.eval.prior ∧
        ∀ k : ℕ, k ≤ R → (∑ u, |(∑ a, (paid (k+1) (t.eval.joint a) u : ℝ)) -
          ∑ b, (paid (k+1) ((t.approx C).joint b) u : ℝ)|) / 2 ≤
          t.size * (1/2 : ℝ)^d := by
  sorry

end Dyadic
end PaidPath
end Response.QRS
end TreeCompression

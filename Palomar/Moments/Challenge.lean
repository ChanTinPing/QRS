module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-!
# Exact posterior-moment preservation under selection

A finite table converts input letters into nonnegative answer masses.
Independent reports give posterior probability vectors at the slots.
The experiment selects a report tuple with weight equal to its fee, then
draws a word by sampling from its updated posterior repeatedly. The row
criterion detects whether fixed-prior moment matching survives that update.
A second characterization asks which positive retention weights preserve
the same order of output moments across arbitrary finite experiments.
-/

noncomputable section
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
abbrev Mass (A : Type*) := A → ℝ≥0
abbrev Table {J : Type*} (A : J → Type*) (B : Type*) := (∀ j,A j) → Mass B

section
variable {J : Type*} {A : J → Type*} {B : Type*}
variable [Fintype B]

def massTotal (x : Mass B) : ℝ≥0 := ∑ b,x b
end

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

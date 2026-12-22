module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators Topology

namespace Palomar.TriangleSampling.Model

noncomputable section
open Finset

abbrev Graph := List (ℕ × ℕ)

def adjacent (g : Graph) (a b : ℕ) : Prop :=
  (a, b) ∈ g ∨ (b, a) ∈ g

def nativeDegreeScale (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) / (Nat.cast 2 : ℝ))

universe u v
variable {α : Type u}
/-- A finite probability law as its nonnegative, normalized mass table. -/
structure FiniteLaw (α : Type u) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

/-- Two finite mass tables differ by at most `ε` on every single event. -/
def EventTVBound (p q : α → ℝ) (ε : ℝ) : Prop :=
  ∀ s : Finset α, |(∑ a ∈ s, p a) - (∑ a ∈ s, q a)| ≤ ε

variable [Fintype α]
/-- Read a deterministic query from a finite mass table. -/
def pushMass {γ : Type v} [DecidableEq γ] (f : α → γ) (p : α → ℝ) (y : γ) : ℝ :=
  ∑ x, if f x = y then p x else 0

/-- Mean of a visible likelihood under the unconditioned visible law. -/
def mean (p : FiniteLaw α) (w : α → ℝ) : ℝ :=
  ∑ a, p.mass a * w a

/-- The pointwise visible mass after conditioning with likelihood `w`. -/
def tiltedMass (p : FiniteLaw α) (w : α → ℝ) (a : α) : ℝ :=
  p.mass a * w a / mean p w

theorem tiltedMass_sum (p : FiniteLaw α) (w : α → ℝ) (hm : mean p w ≠ 0) :
    ∑ a, tiltedMass p w a = 1 := by
  calc
    ∑ a, tiltedMass p w a = (∑ a, p.mass a * w a) * (mean p w)⁻¹ :=
      (Finset.sum_congr rfl fun a _ => div_eq_mul_inv _ _).trans
        (Finset.sum_mul _ _ _).symm
    _ = 1 := mul_inv_cancel₀ hm

theorem tiltedMass_nonneg (p : FiniteLaw α) (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hm : 0 < mean p w) (a : α) :
    0 ≤ tiltedMass p w a :=
  div_nonneg (mul_nonneg (p.nonneg a) (hw a)) hm.le

namespace Predictable
section
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
def mapLaw (p : FiniteLaw α) (f : α → β) : FiniteLaw β where
  mass := pushMass f p.mass
  nonneg _ := sum_nonneg fun x _ => by split; exact p.nonneg x; exact le_rfl
  total := by
    unfold pushMass
    rw [sum_comm]
    calc
      _ = ∑ x, p.mass x := by
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (f x)]
        · exact ite_eq_left rfl
        · intro y _ h
          exact ite_eq_right (Ne.symm h)
        · intro h
          exact (h (mem_univ _)).elim
      _ = 1 := p.total
end

section
variable {α β : Type*} [Fintype α] [Fintype β]
def join (p : FiniteLaw α) (K : α → FiniteLaw β) : FiniteLaw (α × β) where
  mass z := p.mass z.1 * (K z.1).mass z.2
  nonneg z := mul_nonneg (p.nonneg _) ((K _).nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x, p.mass x * (∑ y, (K x).mass y) := by
        refine sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
      _ = ∑ x, p.mass x := by
        refine sum_congr rfl fun x _ => ?_
        rw [(K x).total, mul_one]
      _ = 1 := p.total
end

def uniformFinite (X : Type*) [Fintype X] [Nonempty X] : FiniteLaw X where
  mass := fun _=>1/(Fintype.card X:ℝ)
  nonneg := fun _=>by positivity
  total := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    field_simp [show (Fintype.card X:ℝ)≠0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

section
variable {A : Type*} [Fintype A]
def halfMassL1 (P Q : FiniteLaw A) : ℝ := (∑ a, |P.mass a - Q.mass a|) / (Nat.cast 2 : ℝ)
end
end Predictable

namespace Reference
section
variable {α ι : Type*} [Fintype α] [DecidableEq ι]
noncomputable def eventProb (p : FiniteLaw α) (A : α→Prop) : ℝ := by
  classical
  exact ∑ x, if A x then p.mass x else 0
def avoids (A : ι→α→Prop) (S : Finset ι) (x : α) : Prop := ∀ i∈S,¬A i x
end

section
variable {E V : Type*} [Fintype E] [DecidableEq E]
def bernWeight (q : ℝ) (x : Bool) := if x then q else 1-q

set_option linter.unusedSimpArgs false in
def bitField (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : FiniteLaw (E → Bool) where
  mass w := ∏ e, bernWeight q (w e)
  nonneg w := prod_nonneg (fun e _ => by cases w e <;> simp [bernWeight,hq0,hq1])
  total := by
    rw [← Fintype.piFinset_univ, sum_prod_piFinset]
    simp [bernWeight,Fintype.sum_bool]
def allPresent (S : Finset E) (w : E→Bool) : Prop := ∀ e∈S,w e=true
theorem er_bit_atom_positive {q : ℝ} (hp : 0<q) (hq : q<1) (x : E→Bool) :
    0<(bitField q hp.le hq.le).mass x := by
  change 0<∏ e,bernWeight q (x e)
  apply prod_pos
  intro e _
  cases h : x e
  · simpa [bernWeight,h] using (sub_pos.mpr hq)
  · simpa [bernWeight,h] using hp
end

section
variable {V : Type*} [DecidableEq V]
def triangleRoster (R : Finset V) : Finset (Finset V) := R.powersetCard 3
def triangleMask (t : Finset V) : Finset (Finset V) := t.powersetCard 2
omit [DecidableEq V] in
theorem triangleMask_card {R t : Finset V} (ht : t∈triangleRoster R) :
    (triangleMask t).card=3 := by
  unfold triangleMask
  rw [card_powersetCard,(mem_powersetCard.mp ht).2]
  decide
def maskedVisibleTriangleRoster (R M : Finset (Finset V)) : Finset (Finset V) :=
  R.filter (fun t=>triangleMask t⊆M)
abbrev HiddenMaskBits (M : Finset (Finset V)) := {e : Finset V // e∉M}→Bool
abbrev VisibleMaskBits (M : Finset (Finset V)) := ↥M→Bool

def nativeMaskedFill (M : Finset (Finset V)) (v : VisibleMaskBits M) (h : HiddenMaskBits M) :
    Finset V→Bool :=
  fun e=>if p : e∈M then v ⟨e,p⟩ else h ⟨e,p⟩
def nativeVisibleMaskGood (R : Finset V) (M : Finset (Finset V)) (v : VisibleMaskBits M) : Prop :=
  avoids (fun t=>allPresent (triangleMask t)) (maskedVisibleTriangleRoster (triangleRoster R) M)
    (nativeMaskedFill M v (fun _=>false))
end

section
variable {V : Type*} [Fintype V] [DecidableEq V]
def erTriangleFree (R : Finset V) (x : Finset V→Bool) : Prop :=
  avoids (fun t => allPresent (triangleMask t)) (triangleRoster R) x
end

noncomputable def vetoWeight {α : Type*} (F : α→Prop) (x : α) : ℝ := by
  classical
  exact if F x then 1 else 0

theorem mean_vetoWeight {α : Type*} [Fintype α] (p : FiniteLaw α) (F : α→Prop) :
    mean p (vetoWeight F)=eventProb p F := by
  classical
  unfold mean eventProb vetoWeight
  apply sum_congr rfl
  intro x _
  by_cases h : F x <;> simp [h]

theorem eventProb_of_positive_atom {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω)
    (A : Ω→Prop) (x : Ω) (hA : A x) (hx : 0<p.mass x) :
    0<eventProb p A := by
  classical
  refine hx.trans_le ?_
  unfold eventProb
  calc
    p.mass x = (if A x then p.mass x else 0) := by simp [hA]
    _ ≤ _ := single_le_sum (f := fun y => if A y then p.mass y else 0)
      (fun y _ => by split <;> simp [p.nonneg]) (mem_univ x)

def nativeVetoNormalizedLaw {X : Type*} [Fintype X] (P : FiniteLaw X) (A : X→Prop)
    (h : 0<eventProb P A) : FiniteLaw X where
  mass := tiltedMass P (vetoWeight A)
  nonneg x := by
    apply tiltedMass_nonneg _ _ (fun _=>by unfold vetoWeight; split <;> norm_num) _ x
    rw [mean_vetoWeight]; exact h
  total := by
    apply tiltedMass_sum
    rw [mean_vetoWeight]; exact h.ne'

end Reference

namespace FixedSample
open Predictable Reference

def deletionHost (g : Graph) : SimpleGraph Nat where
  Adj a b := a ≠ b ∧ adjacent g a b
  symm := by
    constructor
    intro a b h
    exact ⟨h.1.symm,h.2.symm⟩
  loopless := by
    constructor
    intro a h
    exact h.1 rfl

theorem edgeBEqLawful : LawfulBEq (ℕ × ℕ) := inferInstance

instance deletionHost_decAdj (g : Graph) :
    DecidableRel (deletionHost g).Adj := fun a b => by
  change Decidable (a ≠ b ∧ ((a, b) ∈ g ∨ (b, a) ∈ g))
  letI : LawfulBEq (ℕ × ℕ) := edgeBEqLawful
  infer_instance

def physicalSampleHost (n : ℕ) (g : Graph) : SimpleGraph (Fin n) where
  Adj x y := (deletionHost g).Adj x.val y.val
  symm := ⟨fun _ _ h => (deletionHost g).symm.symm _ _ h⟩
  loopless := ⟨fun x => (deletionHost g).loopless.irrefl x.val⟩

instance physicalSampleHost_decAdj (n : ℕ) (g : Graph) :
    DecidableRel (physicalSampleHost n g).Adj :=
  fun x y => deletionHost_decAdj g x.val y.val

section
variable {X : Type*}
def forestAdjMatrix (G : SimpleGraph X) (x y : X) : ℝ := by
  classical
  exact if G.Adj x y then 1 else 0
def forestHostDegree (H : Finset X) (A : X → X → ℝ) (x : X) : ℝ := ∑ y ∈ H, A x y
def forestUniformMean (H : Finset X) (f : X→ℝ) : ℝ := (∑ y ∈ H,f y)/(H.card:ℝ)
def forestActualMeanDegree (H : Finset X) (G : SimpleGraph X) : ℝ :=
  forestUniformMean H (forestHostDegree H (forestAdjMatrix G))
end

section
variable {V : Type*} [Fintype V] [DecidableEq V]
def FixedRawHostWindow.mean (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  forestActualMeanDegree (univ : Finset V) G
omit [Fintype V] in
def referenceRosterGraph (R : Finset V) (x : Finset V→Bool) : SimpleGraph V where
  Adj a b := a∈R ∧ b∈R ∧ a≠b ∧ x {a,b}=true
  symm := by
    constructor
    intro a b hab
    exact ⟨hab.2.1,hab.1,hab.2.2.1.symm,(congrArg x (pair_comm b a)).trans hab.2.2.2⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

instance instDecidableAdjReferenceRosterGraph (R : Finset V) (x : Finset V→Bool) :
    DecidableRel (referenceRosterGraph R x).Adj :=
  fun _ _=>inferInstanceAs (Decidable (_∈R ∧ _∈R ∧ _≠_ ∧ x {_,_}=true))
omit [Fintype V] [DecidableEq V] in
theorem reference_zero_bits_triangle_free (U : Finset V) :
    erTriangleFree U (fun _=>false) := by
  intro t ht hp
  have hC := triangleMask_card ht
  obtain ⟨e,he⟩:=card_pos.mp (by rw [hC]; decide)
  exact Bool.noConfusion (hp e he)
end

section
variable {V : Type*} [DecidableEq V]
def literalInducedPairs (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Finset (V×V) :=
  (D ×ˢ D).filter (fun ab => G.Adj ab.1 ab.2)
end

def readEnumerationPairs {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (f : I→V) (E : Finset (V×V)) : Finset (I×I) :=
  univ.filter (fun z=>(f z.1,f z.2)∈E)

/-- Label by one independent uniform permutation after the two blocks
have been joined. The output law depends only on the underlying graph,
not its BFS discovery order. -/
def uniformlyRelabelPairs {I : Type*} [Fintype I] [DecidableEq I]
    (E : Finset (I×I)) : FiniteLaw (Finset (I×I)) :=
  mapLaw (uniformFinite (Equiv.Perm I)) (fun σ=>E.image (Prod.map σ σ))

def applyFiniteRandomKernel {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (P : FiniteLaw X) (K : X→FiniteLaw A) : FiniteLaw A :=
  mapLaw (join P K) Prod.snd

section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
def retainedSliceLaw (U : Finset V) (k : ℕ) (hk : k≤U.card) : FiniteLaw (Finset V) where
  mass S := if S∈U.powersetCard k then 1/((U.powersetCard k).card:ℝ) else 0
  nonneg _ := by split <;> positivity
  total := by
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    have hp : 0<(U.powersetCard k).card := by rw [card_powersetCard]; exact Nat.choose_pos hk
    have hC : ((U.powersetCard k).card:ℝ)≠0 := by exact_mod_cast hp.ne'
    calc
      _ = ((U.powersetCard k).card:ℝ)/(U.powersetCard k).card := by ring
      _ = _ := div_self hC
def criticalReferenceTFLaw (R : Finset V) (q : ℝ) (hq : 0<q) (hq' : q<1) :
    FiniteLaw (Finset V→Bool) where
  mass := tiltedMass (bitField (E:=Finset V) q hq.le hq'.le) (vetoWeight (erTriangleFree R))
  nonneg x := by
    apply tiltedMass_nonneg _ _ (fun _=>by unfold vetoWeight; split <;> norm_num) _ x
    rw [mean_vetoWeight]
    exact eventProb_of_positive_atom _ _ (fun _=>false) (reference_zero_bits_triangle_free R)
      (er_bit_atom_positive hq hq' _)
  total := by
    apply tiltedMass_sum
    rw [mean_vetoWeight]
    exact (eventProb_of_positive_atom _ _ (fun _=>false) (reference_zero_bits_triangle_free R)
      (er_bit_atom_positive hq hq' _)).ne'

def nativeOrdinalSamplePairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (d : V) (S : Finset V) : Finset (Fin k×Fin k) :=
  readEnumerationPairs (fun i : Fin k=>S.toList.getD i.val d) (literalInducedPairs G S)

def nativeHostHoleOrdinalLaw (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) (hk : k≤U.card) (d : V) : FiniteLaw (Finset (Fin k×Fin k)) :=
  mapLaw (retainedSliceLaw U k hk) (nativeOrdinalSamplePairs G k d)

def nativeHostHoleLabelledLaw (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) (hk : k≤U.card) (d : V) : FiniteLaw (Finset (Fin k×Fin k)) :=
  applyFiniteRandomKernel (nativeHostHoleOrdinalLaw G U k hk d) uniformlyRelabelPairs

def nativeERResidualOrdinalLaw (k : ℕ) (q : ℝ) (hq : 0<q) (hq' : q<1) :
    FiniteLaw (Finset (Fin k×Fin k)) :=
  mapLaw (criticalReferenceTFLaw (univ : Finset (Fin k)) q hq hq')
    (fun y=>literalInducedPairs (referenceRosterGraph (univ : Finset (Fin k)) y) univ)

def nativeERResidualLabelledLaw (k : ℕ) (q : ℝ) (hq : 0<q) (hq' : q<1) :
    FiniteLaw (Finset (Fin k×Fin k)) :=
  applyFiniteRandomKernel (nativeERResidualOrdinalLaw k q hq hq') uniformlyRelabelPairs
end

open scoped Classical
abbrev NativeQueryCanvas (n : ℕ) := Option (Fin (n+1) × Finset (Fin n × Fin n))

def nativeCanvasLift {k n : ℕ} (h : k≤n) (E : Finset (Fin k×Fin k)) : NativeQueryCanvas n :=
  some (⟨k,Nat.lt_succ_of_le h⟩,E.image (Prod.map (Fin.castLE h) (Fin.castLE h)))
def nativeCanvasInvalid (n : ℕ) : FiniteLaw (NativeQueryCanvas n) where
  mass x := if x=none then 1 else 0
  nonneg _ := by split <;> norm_num
  total := by simp

def nativeLiteralQ (n : ℕ) (g : Graph) : ℝ :=
  FixedRawHostWindow.mean (physicalSampleHost n g)/((n:ℝ)-1)

def nativeLiteralTunedSize (n : ℕ) (g : Graph) (t : ℝ) : ℕ :=
  ⌊((n:ℝ)-1)/FixedRawHostWindow.mean (physicalSampleHost n g)
      +t*(√(n:ℝ))^((Nat.cast 2 : ℝ) / 3)⌋₊

def nativeLiteralTunedValidity (n : ℕ) (g : Graph) (t : ℝ) : Prop :=
  0<n ∧ nativeLiteralTunedSize n g t≤n ∧ 0<nativeLiteralQ n g ∧ nativeLiteralQ n g<1

def nativeLiteralTunedActual (n : ℕ) (g : Graph) (t : ℝ) : FiniteLaw (NativeQueryCanvas n) :=
  if h : nativeLiteralTunedValidity n g t then
    mapLaw (nativeHostHoleLabelledLaw (physicalSampleHost n g) univ
      (nativeLiteralTunedSize n g t) (by simpa only [card_univ,Fintype.card_fin] using h.2.1)
      ⟨0,h.1⟩) (nativeCanvasLift h.2.1)
  else nativeCanvasInvalid n

def nativeLiteralTunedReference (n : ℕ) (g : Graph) (t : ℝ) : FiniteLaw (NativeQueryCanvas n) :=
  if h : nativeLiteralTunedValidity n g t then
    mapLaw (nativeERResidualOrdinalLaw (nativeLiteralTunedSize n g t) (nativeLiteralQ n g)
      h.2.2.1 h.2.2.2) (nativeCanvasLift h.2.1)
  else nativeCanvasInvalid n

def nativeLiteralFixedSizeActual (n : ℕ) (g : Graph) (k : ℕ) : FiniteLaw (NativeQueryCanvas n) :=
  if h : 0<n ∧ k≤n then
    mapLaw (nativeHostHoleLabelledLaw (physicalSampleHost n g) univ k
      (by simpa only [card_univ,Fintype.card_fin] using h.2) ⟨0,h.1⟩) (nativeCanvasLift h.2)
  else nativeCanvasInvalid n

def nativeLiteralFixedSizeReference (n : ℕ) (g : Graph) (k : ℕ) : FiniteLaw (NativeQueryCanvas n) :=
  if h : k≤n ∧ 0<nativeLiteralQ n g ∧ nativeLiteralQ n g<1 then
    mapLaw (nativeERResidualOrdinalLaw k (nativeLiteralQ n g) h.2.1 h.2.2) (nativeCanvasLift h.1)
  else nativeCanvasInvalid n

def nativeNominalCriticalSize (n : ℕ) (t : ℝ) : ℕ :=
  ⌊(Nat.cast 2 : ℝ) * nativeDegreeScale n + t * (√(n:ℝ))^((Nat.cast 2 : ℝ) / 3)⌋₊

abbrev nativeGrowingNominalSampleCap (n : ℕ) : ℕ :=
  nativeNominalCriticalSize n ((n:ℝ)^(1/10240:ℝ)/8)

def nativeAdjacencyMaskProjection {k : ℕ} (M : Finset (Finset (Fin k)))
    (E : Finset (Fin k×Fin k)) : VisibleMaskBits M := by
  classical
  exact fun t=>decide (∃ u v : Fin k,u≠v ∧ ({u,v}:Finset (Fin k))=t.val ∧ (u,v)∈E)

end FixedSample
end

end Palomar.TriangleSampling.Model

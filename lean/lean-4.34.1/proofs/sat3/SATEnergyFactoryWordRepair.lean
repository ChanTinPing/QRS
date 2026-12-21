module

public import SATEnergyActualBill
public import SATEnergyMatchedWords
@[expose] public section

/-!
# Fitted typed words repair the exact released factory

This assembles the matching-law and local hard/microbatch proofs on the
same physical record. Port relabelling is exactly PaperFactory.layout3.
The three remaining repair charges are the actual touched-clause count,
the repeated-name clauses and coincident soft clocks; the exceptional
word tape is paid separately by the genuine reject probability.
-/
noncomputable section
open scoped Classical BigOperators Topology
namespace Response.SATModel.EnergyBridge
open Filter Finset Response.ER Response.SATGraph
open Response.SATGraph.Bipartite Response.SATGraph.Slate

variable {α : ℝ} (F : PaperFactory α)

abbrev PhysicalN (t : ℕ) := population α F.u t
abbrev PhysicalM (t : ℕ) := t^400*F.u
abbrev leftRead (t : ℕ) (w : FactoryPhysical F t) (s : Ports (PhysicalM F t)) : F.A :=
  book (n := t^400) F.sampler.left w.1.1 ((layout3 (t^400) F.u).symm s)
abbrev rightRead (t : ℕ) (w : FactoryPhysical F t) (s : Ports (PhysicalM F t)) : F.A :=
  book (n := t^400) F.sampler.right w.1.1 ((layout3 (t^400) F.u).symm s)
abbrev typedFit (t : ℕ) (w : FactoryPhysical F t) : Prop :=
  fit (book (n := t^400) F.sampler.left) (book (n := t^400) F.sampler.right) w.1

def factoryChosenCompletion (t : ℕ) (w : FactoryPhysical F t) :
    Completions (factoryPhysicalOpen F t w) := Classical.choice inferInstance

abbrev physicalInventory (t : ℕ) (w : FactoryPhysical F t) : Inventory (PhysicalN F t) (PhysicalM F t) :=
  F.assign t (factoryPhysicalTag F t w)

def wordFactoryFormula (t : ℕ) (w : FactoryPhysical F t) : Formula (PhysicalN F t) (PhysicalM F t) :=
  assemble (physicalInventory F t w) (factoryChosenCompletion F t w).val

def wordFactoryCover (t : ℕ) (w : FactoryPhysical F t) (hit : F.A → Bool) :
    HardCover (wordFactoryFormula F t w) :=
  wordHardCover (physicalInventory F t w) (factoryPhysicalOpen F t w)
    (factoryChosenCompletion F t w) (fun i j => hit (leftRead F t w (i,j)))

/-- These are genuine constraints on the word tables: no promise about
their repair outcome, rooted law, or concentration is hidden here. -/
structure FactoryWordRules (hit warn : F.A → Bool) : Prop where
  rightLegal : ∀ t w, typedFit F t w → ∀ p q : Ports (PhysicalM F t),
    (physicalInventory F t w p).1 = (physicalInventory F t w q).1 →
    (physicalInventory F t w p).2 ≠ (physicalInventory F t w q).2 →
    hit (rightRead F t w p) = true → hit (rightRead F t w q) = true → False
  rightSends : ∀ t w, typedFit F t w → ∀ p q : Ports (PhysicalM F t),
    (physicalInventory F t w p).1 = (physicalInventory F t w q).1 →
    (physicalInventory F t w q).2 = !(physicalInventory F t w p).2 →
    hit (rightRead F t w q) = true → warn (rightRead F t w p) = true
  leftSends : ∀ t w, typedFit F t w → ∀ (i : Fin (PhysicalM F t)) (j : Fin 3),
    (∀ k, k ≠ j → warn (leftRead F t w (i,k)) = true) → hit (leftRead F t w (i,j)) = true

def wordFactoryClockBill (t : ℕ) (w : FactoryPhysical F t) (hit : F.A → Bool) (L : ℕ)
    (self : Fin (PhysicalN F t) → BinaryRequests) (tie : Fin (PhysicalN F t) → ℕ → Bool)
    (fallback : Assignment (PhysicalN F t)) : ℕ :=
  let C := wordFactoryCover F t w hit
  let hist := clockHistory C self tie fallback L
  t^300 + (Finset.univ.filter (fun i : Fin (PhysicalM F t) =>
      ¬ Function.Injective (fun j => (wordFactoryFormula F t w i j).1))).card +
    ∑ i : Fin (PhysicalM F t), (tiePairs (C.Soft i)
      (cavityClocks L (clauseCavity (wordFactoryFormula F t w) self hist i))).card

set_option maxHeartbeats 600000 in
theorem factory_word_repair_on_fit {hit warn : F.A → Bool} (rules : FactoryWordRules F hit warn)
    (t : ℕ) (w : FactoryPhysical F t) (hw : typedFit F t w) (L : ℕ)
    (self : Fin (PhysicalN F t) → BinaryRequests) (tie : Fin (PhysicalN F t) → ℕ → Bool)
    (fallback : Assignment (PhysicalN F t))
    (hself : ∀ x r b, L ≤ r → ¬ self x r b) :
    factoryOpenOpt F t w ≤ wordFactoryClockBill F t w hit L self tie fallback := by
  let _ : Nonempty (OpenGraph (FactorySlots F t) (t^300)) := Garden.sample_graph t
  let G := physicalBaseGraph (book (n := t^400) F.sampler.left)
    (book (n := t^400) F.sampler.right) (h := t^300) w
  have hgood := factoryPhysical_fitted F t w hw
  have hp : factoryPhysicalOpen F t w = moveGraph (layout3 (t^400) F.u) G := rfl
  let e : Completions (moveGraph (layout3 (t^400) F.u) G) := factoryChosenCompletion F t w
  have h := matchedWords_from_pairing (layout3 (t^400) F.u) (physicalInventory F t w)
    (book (n := t^400) F.sampler.left w.1.1) (book (n := t^400) F.sampler.right w.1.1)
    w.2.val G hgood e hit warn (rules.rightLegal t w hw)
      (rules.rightSends t w hw) (rules.leftSends t w hw)
  exact openOpt_le_word_repair h L self tie fallback hself

theorem factory_fitted_word_budget {hit warn : F.A → Bool} (rules : FactoryWordRules F hit warn)
    (t L : ℕ) (self : FactoryPhysical F t → Fin (PhysicalN F t) → BinaryRequests)
    (tie : FactoryPhysical F t → Fin (PhysicalN F t) → ℕ → Bool)
    (fallback : FactoryPhysical F t → Assignment (PhysicalN F t))
    (hself : ∀ w x r b, L ≤ r → ¬ self w x r b) :
    F.repairs t ≤ Probe.avg (factoryPhysicalLaw F t) (fun w =>
      (wordFactoryClockBill F t w hit L (self w) (tie w) (fallback w) : ℝ)) / PhysicalN F t +
      F.ratio t * F.sampler.reject (t^400) (FactoryTapeLength F t) :=
  factory_actual_repair_bill F t _ (fun w hw =>
    factory_word_repair_on_fit F rules t w hw L (self w) (tie w) (fallback w) (hself w))

#print axioms factory_word_repair_on_fit
#print axioms factory_fitted_word_budget
end Response.SATModel.EnergyBridge

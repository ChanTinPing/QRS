module

public import SATEnergyWarnings
public import SATEnergyMicroClock
@[expose] public section

/-!
# Observable loss from one coupled finite timing run

Only the displayed open matching enters its marginal loss. The completion,
hard marks, cavity reports, and globally shared repair assignment are hidden.
The construction of their joint law and its local clock consistency remain
separate obligations.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER Response.SATGraph

variable {n m h : ℕ} {R : Type} [LinearOrder R]

theorem visible_le_completed (v : Inventory n m) (P : OpenGraph (Ports m) h)
    (e : Completions P) (σ : Assignment n) :
    visible v P σ ≤ violations (assemble v e.val) σ := by
  unfold visible violations
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro j
  obtain ⟨hj,hz⟩ := hi j
  change σ (v (e.val (i,j))).1 ≠ (v (e.val (i,j))).2
  rw [restrict_eq P e ⟨(i,j),hj⟩]
  exact hz

theorem no_tie_injOn (s : Finset (Fin 3)) (time : Fin 3 → R)
    (hno : ¬ (tiePairs s time).Nonempty) :
    Set.InjOn time (s : Set (Fin 3)) := by
  intro a ha b hb ht
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (hno ⟨(a,b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab,ht⟩⟩).elim
  · rfl
  · exact (hno ⟨(b,a), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hb,ha⟩,hba,ht.symm⟩⟩).elim

variable {F : Formula n m}

theorem HardCover.violations_le_timing (C : HardCover F) (σ : Assignment n)
    (hs : C.Respects σ) (bad : Finset (Fin m))
    (time : Fin m → Fin 3 → R) (cavity asksFalse : Fin m → Fin 3 → Bool)
    (hgood : ∀ i, i ∉ bad → C.Good i)
    (hfalse : ∀ i, i ∉ bad → C.NoHardTrue i → ∀ j ∈ C.Soft i,
      cavity i j = false → asksFalse i j = true)
    (hfill : ∀ i, i ∉ bad → C.NoHardTrue i → ∀ j ∈ C.Soft i,
      filledBit (C.Soft i) (time i) (cavity i) (asksFalse i) j = true →
      σ (F i j).1 = (F i j).2) :
    violations F σ ≤ bad.card + ∑ i : Fin m, (tiePairs (C.Soft i) (time i)).card := by
  let ties : Finset (Fin m) := Finset.univ.filter
    (fun i => (tiePairs (C.Soft i) (time i)).Nonempty)
  let charged := bad ∪ ties
  have hsub : Finset.univ.filter (fun i : Fin m =>
      ∀ j : Fin 3, σ (F i j).1 ≠ (F i j).2) ⊆ charged := by
    intro i hi
    by_cases hb : i ∈ bad
    · exact Finset.mem_union_left _ hb
    by_cases ht : i ∈ ties
    · exact Finset.mem_union_right _ ht
    exfalso
    have hver := (Finset.mem_filter.mp hi).2
    have hn : C.NoHardTrue i := fun j hj => hver j (hs _ _ hj)
    have hnot : ¬ (tiePairs (C.Soft i) (time i)).Nonempty :=
      fun x => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x⟩)
    obtain ⟨j,hj,hjtrue⟩ := filled_satisfies _ (C.two_soft (hgood i hb) hn)
      _ _ _ (no_tie_injOn _ _ hnot) (hfalse i hb hn)
    exact hver j (hfill i hb hn j hj hjtrue)
  have hsum : ties.card ≤ ∑ i : Fin m, (tiePairs (C.Soft i) (time i)).card := by
    rw [show ties = _ from rfl, Finset.card_filter]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with he
    · exact Finset.one_le_card.mpr he
    · exact Nat.zero_le _
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left hsum _)

/-- Same actual open matching supplies both the objective and the hidden
cover carrying a clock. No independence is inferred by forgetting data. -/
theorem openOpt_le_timing (v : Inventory n m) (P : OpenGraph (Ports m) h)
    (e : Completions P) (C : HardCover (assemble v e.val)) (σ : Assignment n)
    (hs : C.Respects σ) (bad : Finset (Fin m))
    (time : Fin m → Fin 3 → R) (cavity asksFalse : Fin m → Fin 3 → Bool)
    (hgood : ∀ i, i ∉ bad → C.Good i)
    (hfalse : ∀ i, i ∉ bad → C.NoHardTrue i → ∀ j ∈ C.Soft i,
      cavity i j = false → asksFalse i j = true)
    (hfill : ∀ i, i ∉ bad → C.NoHardTrue i → ∀ j ∈ C.Soft i,
      filledBit (C.Soft i) (time i) (cavity i) (asksFalse i) j = true →
      σ (assemble v e.val i j).1 = (assemble v e.val i j).2) :
    openOpt v P ≤ bad.card + ∑ i : Fin m, (tiePairs (C.Soft i) (time i)).card :=
  ((openOpt_le v P σ).trans (visible_le_completed v P e σ)).trans
    (C.violations_le_timing σ hs bad time cavity asksFalse hgood hfalse hfill)

/-- The open-graph average is evaluated under exactly the public marginal of
the same hidden law whose successful coupled repairs are charged. -/
theorem avg_openOpt_le_hidden_bill {X : Type} [Fintype X]
    (v : Inventory n m) (μ : Probe.Law X)
    (P : X → OpenGraph (Ports m) h) (bill : X → ℕ)
    (hbill : ∀ x, openOpt v (P x) ≤ bill x) :
    Probe.avg (Response.SATGraph.push μ P) (fun p => (openOpt v p : ℝ)) ≤
      Probe.avg μ (fun x => (bill x : ℝ)) := by
  rw [Response.SATGraph.avg_push]
  exact Probe.mono μ fun x => by exact_mod_cast hbill x

#print axioms visible_le_completed
#print axioms no_tie_injOn
#print axioms HardCover.violations_le_timing
#print axioms openOpt_le_timing
#print axioms avg_openOpt_le_hidden_bill
end Response.SATModel.EnergyBridge

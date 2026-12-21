module

public import SATEnergyBridge
@[expose] public section

/-!
# Deterministic hard-warning reduction for a finite formula

A forced false literal sends a warning to that clause. A clause receiving
warnings from its other two ports sends an actual hit back, forcing that
literal true. Therefore a locally legal clause not yet satisfied by the
hard assignment has at least two soft ports. This file makes no stochastic
claim about the soft microbatches or the input marking law.
-/

open scoped Classical
noncomputable section
namespace Response.SATModel.EnergyBridge

open Finset

variable {n m : ℕ}

/-- A single proposed marking. Conditions are imposed clause by clause, so
bad neighborhoods can be charged explicitly. -/
structure HardCover (F : Formula n m) where
  mark : Fin n → Option Bool
  hit : Fin m → Fin 3 → Bool
  warn : Fin m → Fin 3 → Bool

namespace HardCover
variable {F : Formula n m} (C : HardCover F)

def Soft (i : Fin m) : Finset (Fin 3) :=
  Finset.univ.filter (fun j => C.mark (F i j).1 = none)

def NoHardTrue (i : Fin m) : Prop :=
  ∀ j, C.mark (F i j).1 ≠ some (F i j).2

def Good (i : Fin m) : Prop :=
  (∀ j, C.hit i j = true → C.mark (F i j).1 = some (F i j).2) ∧
  (∀ j, C.mark (F i j).1 = some (!(F i j).2) → C.warn i j = true) ∧
  (∀ j, (∀ k, k ≠ j → C.warn i k = true) → C.hit i j = true)

theorem two_soft {i : Fin m} (hg : C.Good i) (ht : C.NoHardTrue i) :
    2 ≤ (C.Soft i).card := by
  by_contra! hsmall
  have hle : (C.Soft i).card ≤ 1 := by omega
  have hw : ∃ j : Fin 3, ∀ k, k ≠ j → k ∉ C.Soft i := by
    by_cases hs : (C.Soft i).Nonempty
    · obtain ⟨j,hj⟩ := hs
      exact ⟨j, fun k hne hk => hne ((Finset.card_le_one.mp hle) k hk j hj)⟩
    · exact ⟨0, fun k _ hk => hs ⟨k,hk⟩⟩
  obtain ⟨j,hj⟩ := hw
  apply ht j
  apply hg.1
  apply hg.2.2
  intro k hne
  apply hg.2.1
  have hnone : C.mark (F i k).1 ≠ none := by
    intro h
    apply hj k hne
    simp [Soft,h]
  generalize hb : (F i k).2 = b at *
  cases he : C.mark (F i k).1 with
  | none => exact (hnone he).elim
  | some v =>
    have hne' : v ≠ b := fun e => ht k (he.trans (congrArg some (e.trans hb.symm)))
    cases v <;> cases b <;> simp_all

def Respects (σ : Assignment n) : Prop :=
  ∀ x b, C.mark x = some b → σ x = b

/-- A deterministic ledger: hard-stage defects and residual-stage defects
pay at most once each, even when their lists overlap. -/
theorem violations_le (σ : Assignment n) (hs : C.Respects σ)
    (bad residual : Finset (Fin m))
    (hgood : ∀ i, i ∉ bad → C.Good i)
    (hrepair : ∀ i, i ∉ residual → C.NoHardTrue i →
      2 ≤ (C.Soft i).card → ∃ j, σ (F i j).1 = (F i j).2) :
    violations F σ ≤ bad.card + residual.card := by
  unfold violations
  apply (Finset.card_le_card (t := bad ∪ residual) ?_).trans (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_cases hb : i ∈ bad
  · exact Finset.mem_union_left _ hb
  by_cases hr : i ∈ residual
  · exact Finset.mem_union_right _ hr
  have hn : C.NoHardTrue i := by
    intro j hj
    exact hi j (hs _ _ hj)
  obtain ⟨j,hj⟩ := hrepair i hr hn (C.two_soft (hgood i hb) hn)
  exact (hi j hj).elim

theorem opt_le_defects (σ : Assignment n) (hs : C.Respects σ)
    (bad residual : Finset (Fin m))
    (hgood : ∀ i, i ∉ bad → C.Good i)
    (hrepair : ∀ i, i ∉ residual → C.NoHardTrue i →
      2 ≤ (C.Soft i).card → ∃ j, σ (F i j).1 = (F i j).2) :
    opt F ≤ bad.card + residual.card :=
  (opt_le F σ).trans (C.violations_le σ hs bad residual hgood hrepair)

end HardCover

def sees (F : Formula n m) (hit : Fin m → Fin 3 → Bool) (x : Fin n) (b : Bool) : Prop :=
  ∃ i j, (F i j).1 = x ∧ (F i j).2 = b ∧ hit i j = true

def markFromHits (F : Formula n m) (hit : Fin m → Fin 3 → Bool)
    (x : Fin n) : Option Bool :=
  if sees F hit x true then some true else if sees F hit x false then some false else none

def hardFromHits (F : Formula n m) (hit : Fin m → Fin 3 → Bool) : HardCover F where
  mark := markFromHits F hit
  hit := hit
  warn i j := decide (sees F hit (F i j).1 (!(F i j).2))

/-- No need to delete the parent port explicitly in this warning test:
the opposite-sign requirement already excludes the parent itself. -/
theorem hardFromHits_good (F : Formula n m) (hit : Fin m → Fin 3 → Bool)
    (i : Fin m)
    (hlegal : ∀ j, hit i j = true → ¬ (sees F hit (F i j).1 true ∧
      sees F hit (F i j).1 false))
    (hclause : ∀ j, (∀ k, k ≠ j →
      sees F hit (F i k).1 (!(F i k).2)) → hit i j = true) :
    (hardFromHits F hit).Good i := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have one : sees F hit (F i j).1 (F i j).2 := ⟨i,j,rfl,rfl,hj⟩
    have legal := hlegal j hj
    generalize ht : (F i j).2 = b at one ⊢
    cases b
    · have hf : ¬ sees F hit (F i j).1 true := fun h => legal ⟨h,one⟩
      simp [hardFromHits,markFromHits,hf,one]
    · simp [hardFromHits,markFromHits,one]
  · intro j hj
    change markFromHits F hit (F i j).1 = some (!(F i j).2) at hj
    change decide (sees F hit (F i j).1 (!(F i j).2)) = true
    apply decide_eq_true
    unfold markFromHits at hj
    cases hb : (F i j).2 <;> split_ifs at hj <;> simp_all
  · intro j hj
    exact hclause j (fun k hk => of_decide_eq_true (hj k hk))

#print axioms HardCover.two_soft
#print axioms HardCover.violations_le
#print axioms HardCover.opt_le_defects
#print axioms hardFromHits_good
end Response.SATModel.EnergyBridge

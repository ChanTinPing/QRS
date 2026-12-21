module

public import TrueFourCycleDirectDebtLimit
public import TrueFourCycleDirectCrossingGeometry
public import TrueFourCycleNonincidentOrderedRimLimit
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped BigOperators
noncomputable section

abbrev DirectFourLabels (n : ℕ) := {v : Fin 4→Fin n // Function.Injective v}

def directNamedRoots {n : ℕ} (v : DirectFourLabels n) : Finset ℕ :=
  Finset.univ.image (fun j=> (v.val j).val)

def directStaticSeedCells {n : ℕ} (v : DirectFourLabels n) : Finset (Finset Edge) :=
  (tetraNamedSeed (directNamedRoots v)).powerset

theorem direct_roots_card {n : ℕ} (v : DirectFourLabels n) :
    (directNamedRoots v).card=4 := by
  unfold directNamedRoots
  have hInjective : Function.Injective (fun j : Fin 4 => (v.val j).val) :=
    Fin.val_injective.comp v.property
  rw [Finset.card_image_of_injective _ hInjective]
  simp

theorem direct_static_cells_card {n : ℕ} (v : DirectFourLabels n) :
    (directStaticSeedCells v).card=64 := by
  have h := twice_tetraNamedSeed_card (directNamedRoots v)
  rw [direct_roots_card] at h
  have h6 : (tetraNamedSeed (directNamedRoots v)).card=6 := by omega
  simp [directStaticSeedCells,h6]

/-- The actual seed on every labelled placement is among the same
deterministic 64 support cells, including the absent-chord patterns. -/
theorem direct_literal_seed_mem {n : ℕ} (v : DirectFourLabels n)
    (g : Graph) (hG : ∀ e∈g.toFinset,e.1<e.2) :
    within (directNamedRoots v) g.toFinset∈directStaticSeedCells v := by
  classical
  apply Finset.mem_powerset.mpr
  intro e h
  have hh := Finset.mem_filter.mp h
  exact mem_tetraNamedSeed.mpr ⟨hh.2.1,hh.2.2,hG e hh.1⟩

theorem direct_four_labels_card_le (n : ℕ) : Fintype.card (DirectFourLabels n)≤n^4 := by
  simpa using Fintype.card_le_of_injective
    (Subtype.val : DirectFourLabels n→(Fin 4→Fin n)) Subtype.val_injective

/-- Nonnegative charges on one observed exact seed can be summed over
every static possible seed, not divided by the observed host event. -/
theorem direct_each_exact_seed_counted {n : ℕ} (g : Graph)
    (hG : ∀ e∈g.toFinset,e.1<e.2)
    (C : DirectFourLabels n→Finset Edge→ℝ) (hC : ∀ v S,0≤C v S) :
    (∑ v : DirectFourLabels n,C v (within (directNamedRoots v) g.toFinset)) ≤
      ∑ v : DirectFourLabels n,∑ S∈directStaticSeedCells v,
        if within (directNamedRoots v) g.toFinset=S then C v S else 0 := by
  classical
  apply Finset.sum_le_sum
  intro v _
  have h := Finset.single_le_sum (s:=directStaticSeedCells v)
    (a:=within (directNamedRoots v) g.toFinset)
    (f:=fun S=>if within (directNamedRoots v) g.toFinset=S then C v S else 0)
    (by
      intro S _
      change 0 ≤ (if within (directNamedRoots v) g.toFinset = S then C v S else 0)
      split
      · exact hC _ _
      · exact le_rfl) (direct_literal_seed_mem v g hG)
  simpa using h

end
end JSP960.TrueFourCycle

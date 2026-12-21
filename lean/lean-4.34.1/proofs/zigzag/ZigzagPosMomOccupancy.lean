module

public import ZigzagPosMomScreen
public import ZigzagRepairNextMoved
public import ZigzagRepairNextWindow
@[expose] public section

/-! The two sparse tests follow from a single bound on the union
of shared classes. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots
variable {x b k g m : ℕ} {P Q : Finset (Block x)} {D : ℝ}

abbrev Perm (x : ℕ) := Equiv.Perm (univ : Block x)

theorem match_vertices (p : Witness.Shape P b g) (Q : Finset (Block x)) (σ : Perm x) :
    b*(topMatches univ (topBlocks P b) (topBlocks Q b) σ).card ≤
      (Witness.shared P (rename σ.symm Q)).card := by
  let A := topBlocks P b ∩ topBlocks (rename σ.symm Q) b
  have sub : A ⊆ P ∩ rename σ.symm Q := by
    intro U hu
    obtain ⟨s,t⟩ := mem_inter.mp hu
    exact mem_inter.mpr ⟨(mem_filter.mp s).1,(mem_filter.mp t).1⟩
  have dis : (A : Set (Block x)).PairwiseDisjoint id :=
    fun _ h _ j => p.dis (mem_inter.mp (sub h)).1 (mem_inter.mp (sub j)).1
  have size : ∀ U ∈ A, U.card = b := fun _ hu => (mem_filter.mp (mem_inter.mp hu).1).2
  rw [topMatches_eq_inter_rename,← topBlocks_rename,← topVertices_card_of_disjoint dis size]
  exact card_le_card (biUnion_subset_biUnion_of_subset_left id sub)

theorem sparse_tests (p : Witness.Shape P b g) (q : Witness.Shape Q b g) (σ : Perm x)
    (sep : Witness.Separated P (rename σ.symm Q) m D) (hm : 5*m ≤ 4*b)
    (hb : 0 < b) (room : 4*(b:ℝ)*(2*D^5*b+1) ≤ x/2)
    (small : 16*(b:ℝ)*(Witness.shared P (rename σ.symm Q)).card ≤ x) :
    4*b*(b*(topMatches univ (topBlocks P b) (topBlocks Q b) σ).card) ≤ x ∧
      cellOccupancy ((remainingCells univ P Q b σ).filter
        (fun c => 4*b < 5*(cellVertices c).card)) ≤ x/(4*b) := by
  let j := (Witness.shared P (rename σ.symm Q)).card
  have sj : 4*(b:ℝ)*j ≤ x/4 := by unfold j;linarith only [small]
  have bn : 0 < 4*b := by omega
  have h : x < 4*b*(x/(4*b)+1) := Nat.lt_mul_div_succ _ bn
  have r : (x:ℝ) < 4*b*((x/(4*b):ℕ)+1:ℝ) := by exact_mod_cast h
  constructor
  · refine (Nat.mul_le_mul_left (4*b) (match_vertices p Q σ)).trans ?_
    have e : 4*(b:ℝ)*j ≤ x := by linarith only [sj,Nat.cast_nonneg (α:=ℝ) x]
    exact_mod_cast e
  have a : (j:ℝ)+2*D^5*b ≤ (x/(4*b):ℕ) := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<4*b)).mp
    linarith only [r,room,sj,Nat.cast_nonneg (α:=ℝ) x]
  have occ := sep.sparse σ p q hm a
  unfold sparseSide crossCells at occ
  rw [show restrictRows univ P = P by simp [restrictRows]] at occ
  refine le_trans (b:=cellOccupancy _) ?_ occ
  refine sum_le_sum_of_subset ?_
  intro c hc
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩

theorem room_window {x b : ℕ → ℕ} {α : ℝ} (h : Peak x b α) :
    ∀ᶠ i in atTop, 4*(b i:ℝ)*(2*(Witness.charge (x i))^5*b i+1) ≤ x i/2 := by
  let K (a : ℝ) (ha : 0 < a) := OrderAt.fixed h.large ha
  have e := K 2 (by norm_num)
  have q := ((e.mul ((Witness.charge_rate h.large).nat 5)).mul h.small).add
    (K 1 zero_lt_one) h.large
  exact (((K 4 (by norm_num)).mul h.small).mul q |>.smaller
    ((OrderAt.base h.large).div e) h.large (by norm_num)).mono fun _ a => a.le

#print axioms sparse_tests
end CountGate

end Response.Zigzag.Replica.FibreRepair

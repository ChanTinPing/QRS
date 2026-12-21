module

public import ZigzagRepairNextScreen
@[expose] public section

/-! Deterministic consequences of screening both placements. A large
nonidentical cell is charged to a short explicit list of rows or columns. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P Q : Finset (Block n)} {L : Block n → Prop} {X : Graph n}
  {g m : ℕ} {D : ℝ} {A U : Block n}

theorem Screen.high (h : Screen L P b g m D X) (hL : L U)
    (leg : Disjoint X.val (inside U)) (lo : b ≤ U.card+g) (hi : U.card ≤ b)
    (ha : A ∈ P) (large : m ≤ (U ∩ A).card) :
    ∃ B ∈ P, 4*b < 5*(U ∩ B).card := by
  by_contra! mid
  have test : Middle P b m U := by
    simp_rw [Middle,show ∀ B : Block n, B ∩ U = U ∩ B from fun _ => inter_comm _ _]
    exact ⟨mid,A,ha,large⟩
  have mem : U ∈ (middleSets P U.card b m).filter L :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,test⟩,hL⟩
  have member : U.card ∈ interval b g :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),lo⟩
  exact h.1.not_ge ((count_hit mem leg).trans (single_le_sum
    (f:=fun u => countIn ((middleSets P u b m).filter L) X) (fun _ _ => count_nn _ _) member))

theorem Screen.outside (h : Screen L P b g m D X) (hL : L U)
    (leg : Disjoint X.val (inside U)) (lo : b ≤ U.card+g) (hi : U.card ≤ b)
    (ha : A ∈ P) (high : 4*b < 5*(U ∩ A).card) : (U \ A).card ≤ 1 := by
  by_contra! hr
  have sum := card_sdiff_add_card_inter U A
  let p := ((U ∩ A).card,(U \ A).card)
  have hp : p ∈ options b g := by
    apply mem_filter.mpr
    unfold p
    simp only [mem_product,mem_range]
    omega
  have e : U ∈ (nearSets A p.1 p.2).filter L := mem_filter.mpr ⟨near_mem _ _,hL⟩
  let f (A : Block n) (q : ℕ × ℕ) := countIn ((nearSets A q.1 q.2).filter L) X
  have e₁ := single_le_sum (f:=f A) (fun _ _ => count_nn _ _) hp
  have e₂ := single_le_sum (f:=fun B => ∑ q ∈ options b g, f B q)
    (fun _ _ => sum_nonneg fun _ _ => count_nn _ _) ha
  exact h.2.1.not_ge ((count_hit e leg).trans (e₁.trans e₂))

theorem Screen.close (h : Screen L P b g m D X) (s : Shape P b g) (hm : 2 ≤ m)
    (hL : L U) (leg : Disjoint X.val (inside U)) (lo : b ≤ U.card+g) (hi : U.card ≤ b)
    (ha : A ∈ P) (large : m ≤ (U ∩ A).card) : (U \ A).card ≤ 1 := by
  obtain ⟨B,hB,hhigh⟩ := h.high hL leg lo hi ha large
  have small := h.outside hL leg lo hi hB hhigh
  by_cases eq : A = B
  · exact eq.symm ▸ small
  have sub : U ∩ A ⊆ U \ B := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1,disjoint_left.mp (s.dis ha hB eq) (mem_inter.mp hx).2⟩
  have e := card_le_card sub
  omega

def marked (L : Block n → Prop) (P : Finset (Block n)) (X : Graph n) :=
  P.filter fun A => 1 ≤ links L A X

theorem Screen.marked_bound (h : Screen L P b g m D X) :
    ((marked L P X).card:ℝ) ≤ D^5 := by
  refine le_trans ?_ h.2.2
  calc
    _ = ∑ _ ∈ marked L P X, (1:ℝ) := by simp
    _ ≤ ∑ A ∈ marked L P X, links L A X := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      add_nonneg (count_nn _ _) (count_nn _ _)

theorem marked_of_extra (hL : L U) (leg : Disjoint X.val (inside U))
    (ha : A ∈ P) (extra : (U \ A).card = 1) (close : (A \ U).card ≤ 1) :
    A ∈ marked L P X := by
  have freq := card_sdiff_add_card_inter A U
  rw [inter_comm] at freq
  have e := near_mem A U
  rw [extra] at e
  apply mem_filter.mpr
  refine ⟨ha,?_⟩
  rcases show (U ∩ A).card = A.card ∨ (U ∩ A).card = A.card-1 by omega with h|h
  · rw [h] at e
    exact (count_hit (mem_filter.mpr ⟨e,hL⟩) leg).trans (le_add_of_nonneg_right (count_nn _ _))
  rw [h] at e
  exact (count_hit (mem_filter.mpr ⟨e,hL⟩) leg).trans (le_add_of_nonneg_left (count_nn _ _))

end Witness

end Response.Zigzag.Replica.FibreRepair

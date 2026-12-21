module

public import ZigzagTransCover
public import ZigzagCellOccupancyBound
public import ZigzagTransGate
@[expose] public section

/-! Withheld common edges reduce the corresponding cell's activity.
Their full compensation still costs at most the ordinary activity. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard Slots
variable {V S D : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {m : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {row : I → Block n}
  {Q : Finset (Block n)} {A : Finset (CellWitness I Q (Fin n))}


def freeActivity {J : Type} (H : ER.Edges n) (c : CellWitness I J (Fin n)) :=
  (2:ℝ)^(inside (cellVertices c) \ H).card - 1

omit [Fintype I] [DecidableEq I] in
theorem freeActivity_nn (H : ER.Edges n) (c : CellWitness I Q (Fin n)) :
    0 ≤ freeActivity H c :=
  sub_nonneg.mpr (one_le_pow₀ (by norm_num))

omit [Fintype I] [DecidableEq I] in
theorem activity_pay (H : ER.Edges n) (c : CellWitness I Q (Fin n)) :
    freeActivity H c * (2:ℝ)^(inside (cellVertices c) ∩ H).card ≤ overlapWeight c := by
  rw [freeActivity,overlapWeight,sub_mul,one_mul,← pow_add,card_sdiff_add_card_inter,inside_size]
  exact sub_le_sub_left (one_le_pow₀ (by norm_num)) _

omit [Fintype I] [DecidableEq I] in
theorem exposed_activity (hp : Q ∈ parts V b k)
    (fit : cellFit V (fun j : Q => j.val) A σ)
    (ha : admissible H (rename σ.symm Q) m) :
    (∏ c ∈ A, freeActivity H c) * (2:ℝ)^exposed (rename σ.symm Q) (A.biUnion cellVertices) H ≤
      (2:ℝ)^repetitions cellColumn A * ∏ c ∈ A, overlapWeight c := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (exposure_cells hp fit ha)) (prod_nonneg fun _ _ => freeActivity_nn _ _)).trans ?_
  rw [pow_add,← mul_assoc,mul_comm _ ((2:ℝ)^repetitions _ _),← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => mul_nonneg (freeActivity_nn _ _) (by positivity))
      (fun _ _ => activity_pay _ _)) (by positivity)

theorem cell_places (h : Wide n) (p : Placement V Q H b k)
    (rdis : Pairwise (fun i j => Disjoint (row i) (row j)))
    (Ω : Finset (Equiv.Perm V))
    (ha : ∀ σ ∈ Ω, admissible H (rename σ.symm Q) (holeLimit n))
    (small : ∀ σ ∈ Ω, (cellOccupancy (activeCells V row (fun j : Q => j.val) σ):ℝ) ≤
      (n:ℝ)^(0.45:ℝ)) (τ : Equiv.Perm V) :
    (∏ c ∈ A, freeActivity H c) * (∑ σ ∈ (cellSelection V row (fun j : Q => j.val) Ω A).filter
      (fixedSlots V (A.biUnion cellVertices) τ), weight H Q σ) ≤
      exp (mean V Q H+overhead n b)*(2:ℝ)^repetitions cellColumn A*(∏ c ∈ A, overlapWeight c)*
        ((V.card-cellOccupancy A).factorial:ℝ) := by
  let G := (cellSelection V row (fun j : Q => j.val) Ω A).filter
    (fixedSlots V (A.biUnion cellVertices) τ)
  by_cases g : G.Nonempty
  · obtain ⟨σ,hs⟩ := g
    obtain ⟨ha',fix⟩ := mem_filter.mp hs
    obtain ⟨ho,sub⟩ := mem_filter.mp ha'
    have dis : (A : Set (CellWitness I Q (Fin n))).PairwiseDisjoint cellVertices :=
      fun _ hi _ hj ne => activeCells_pairwiseDisjoint V _ _ rdis
        (separate_columns p.part) σ (sub hi) (sub hj) ne
    have sv : A.biUnion cellVertices ⊆ V := biUnion_subset.mpr fun _ ht =>
      ((cellCatalogue_mem V row _).mp (mem_filter.mp (sub ht)).1).1.trans inter_subset_right
    have sz : ((A.biUnion cellVertices).card:ℝ) ≤ (n:ℝ)^(0.45:ℝ) := by
      rw [cellOccupancy_union dis]
      exact (Nat.cast_le.mpr (cellOccupancy_mono sub)).trans (small σ ho)
    have t := complete_bound h p sv sz σ G
      (fun ρ hr x hx => ((mem_filter.mp hr).2 x hx).trans (fix x hx).symm)
      (fun _ hr => ha _ (mem_filter.mp (mem_filter.mp hr).1).1)
    rw [cellOccupancy_union dis] at t
    refine (mul_le_mul_of_nonneg_left t (prod_nonneg fun _ _ => freeActivity_nn _ _)).trans ?_
    have pay := exposed_activity p.part (cellFit_of_active sub) (ha σ ho)
    convert mul_le_mul_of_nonneg_left pay
      (show 0 ≤ ((V.card-cellOccupancy A).factorial:ℝ)*exp (mean V Q H+overhead n b)
       by positivity) using 1 <;> ring
  rw [show (cellSelection V row (fun j : Q => j.val) Ω A).filter
    (fixedSlots V (A.biUnion cellVertices) τ) = ∅ from not_nonempty_iff_eq_empty.mp g,sum_empty,mul_zero]
  exact mul_nonneg (mul_nonneg (by positivity)
    (prod_nonneg fun _ _ => sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) (by positivity)

#print axioms cell_places

end Response.Zigzag.Replica.FibreRepair.Transition
end

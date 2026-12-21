module

public import ZigzagTransOpenMarks
@[expose] public section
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


theorem separate_columns (hp : P ∈ parts V b k) :
    Pairwise fun i j : P => Disjoint i.val j.val :=
  fun i j ne => (mem_filter.mp hp).2.2.2 _ i.property _ j.property (fun h => ne (Subtype.ext h))

theorem count_holes (hp : P ∈ parts V b k) (H : ER.Edges n) :
    (internal P ∩ H).card = ∑ D ∈ P, (inside D ∩ H).card := by
  have eq : internal P ∩ H = P.biUnion (fun D => inside D ∩ H) := by
    ext e
    simp only [internal,mem_inter,mem_biUnion]
    exact ⟨fun ⟨⟨D,hd,he⟩,hh⟩ => ⟨D,hd,he,hh⟩,fun ⟨D,hd,he,hh⟩ => ⟨⟨D,hd,he⟩,hh⟩⟩
  rw [eq,card_biUnion]
  intro D hd U hu ne
  exact disjoint_left.mpr fun _ he hf =>
    disjoint_left.mp ((mem_filter.mp hp).2.2.2 D hd U hu ne)
      (mem_product.mp (mem_filter.mp (mem_inter.mp he).1).1).1
      (mem_product.mp (mem_filter.mp (mem_inter.mp hf).1).1).1

theorem moved_count (hp : P ∈ parts V b k) (H : ER.Edges n) (σ : Equiv.Perm V) :
    (internal (rename σ.symm P) ∩ H).card =
      ∑ D : P, (inside (D.val.image (move σ.symm)) ∩ H).card := by
  rw [count_holes (Slots.legal σ.symm hp),rename,sum_image (block_inj _).injOn]
  exact (sum_attach P (fun D => (inside (D.image (move σ.symm)) ∩ H).card)).symm

def admissible (H : ER.Edges n) (P : Finset (Block n)) (M : ℕ) :=
  (internal P ∩ H).card ≤ M ∧ ∀ D ∈ P, (inside D ∩ H).card ≤ 1

theorem selected (hp : P ∈ parts V b k) (fix : fixedSlots V S τ σ)
    (hv : H ⊆ inside V) {M : ℕ} (ha : admissible H (rename σ.symm P) M) :
    (2:ℝ)^(internal (rename σ.symm P) ∩ H).card =
      ∏ D : P, markCount D.val (choices S τ H D.val) (freeEnds V S) σ := by
  rw [moved_count hp,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun D _ => ?_
  rw [marked_count fix hv]
  have h := ha.2 (D.val.image (move σ.symm)) (mem_image_of_mem _ D.property)
  interval_cases z : (inside (D.val.image (move σ.symm)) ∩ H).card <;> norm_num

def colCharge (S : Block n) (τ : Equiv.Perm V) (H : ER.Edges n) (D : Block n) (m : ℕ) :=
  ∑ e ∈ available S τ H D, slotWeight D (freeEnds V S (some e)) m

theorem placement_sum (hp : P ∈ parts V b k) (hs : S ⊆ V) (hv : H ⊆ inside V)
    (τ : Equiv.Perm V) (Ω : Finset (Equiv.Perm V))
    (fix : ∀ σ ∈ Ω, fixedSlots V S τ σ)
    {M : ℕ} (ha : ∀ σ ∈ Ω, admissible H (rename σ.symm P) M)
    (hm : 0 < m) (short : m + 2*M ≤ V.card-S.card) :
    (∑ σ ∈ Ω, (2:ℝ)^(internal (rename σ.symm P) ∩ H).card) ≤
      (V.card-S.card).factorial * exp (∑ D : P, colCharge S τ H D.val m) := by
  have small (σ) (h : σ ∈ Ω) (f : P → Option (Pair n))
      (hf : ∀ i, f i ∈ choices S τ H i.val)
      (fit : fits (fun i => freeEnds V S (f i)) Subtype.val σ) :
      m + (∑ i, (freeEnds V S (f i)).card) ≤ V.card-S.card := by
    have hh := (ha σ h).1
    rw [moved_count hp] at hh
    refine le_trans (Nat.add_le_add_left (le_trans ?_ (Nat.mul_le_mul_left 2 hh)) _) short
    rw [mul_sum]
    exact sum_le_sum fun i _ => choice_size (fix σ h) hv (hf i) (fit i)
  rw [sum_congr rfl (fun σ h => selected hp (fix σ h) hv (ha σ h)),exp_sum]
  refine (mark_average τ Subtype.val (fun i : P => choices S τ H i.val)
    (freeEnds V S) Ω hs (free_sub _ _) (free_disjoint _ _) (separate_columns hp)
    fix hm small).trans ?_
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (by positivity)
  · exact fun _ _ => sum_nonneg fun _ _ => by unfold slotWeight; positivity
  intro D _
  rw [choices,sum_insert (by simp),sum_image (Option.some_injective _).injOn]
  simp only [freeEnds,slotWeight,card_empty,Nat.descFactorial_zero,Nat.cast_one,pow_zero,div_one]
  rw [add_comm]
  exact add_one_le_exp _
#print axioms placement_sum

end Response.Zigzag.Replica.FibreRepair.Transition
end

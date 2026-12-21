module

public import ZigzagTransCylinder
public import ZigzagPosMomScore
@[expose] public section

/-! The single placement exponential moment, parametrized by an
arbitrary host block and the full residual intersection. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

open Residue Hazard Slots
variable {n b k M : ℕ} {V S D T : Block n} {P : Finset (Block n)} {H : ER.Edges n}
  {τ σ : Equiv.Perm V} {d : ℝ} {e f : Pair n}


open Filter
open scoped Topology
variable {U : Block n} {T z : ℝ}

def edgeDelta (V U : Block n) (P : Finset (Block n)) (σ : Equiv.Perm V) : ℝ :=
  ((internal P).card:ℝ) * (inside (U∩V)).card / (inside V).card -
    (inside U ∩ internal (rename σ.symm P)).card

def swingBound (n b : ℕ) (T : ℝ) :=
  (T*(2*b*b:ℝ))*(T*(n*(b:ℝ)^2))

theorem moment_delta (p : Placement V P H b k) (hb : 2 ≤ b) (U : Block n) (tn : 0 ≤ T) :
    (∑ σ : Equiv.Perm V, exp (T * edgeDelta V U P σ)) ≤ exp (swingBound n b T)*V.card.factorial := by
  have sub (D : Block n) (hD : D ∈ P) : D ⊆ V :=
    mem_powerset.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp p.part).1 hD)).1
  have dis : (P : Set (Block n)).PairwiseDisjoint id :=
    fun _ hD _ hE ne => (mem_filter.mp p.part).2.2.2 _ hD _ hE ne
  have cap (D : Block n) (hD : D ∈ P) : D.card ≤ b :=
    (mem_Ico.mp (mem_filter.mp (mem_powerset.mp (mem_filter.mp p.part).1 hD)).2).2.le
  let C := U ∩ V
  have cv : C ⊆ V := inter_subset_right
  let μ := localBench V.card C.card b (internal P).card (topBlocks P b).card T 0
  let F (σ : Equiv.Perm V) := exp (μ - localScore (rename σ P) C b T 0)
  have bound : ∑ σ, F σ ≤ exp (localSwing b T 0 * μ)*V.card.factorial :=
    localScore_exp_bound cv sub dis cap hb tn le_rfl
  have eq (σ : Equiv.Perm V) : exp (T*edgeDelta V U P σ) = F σ.symm := by
    have sub' : internal (rename σ.symm P) ⊆ inside V := by
      intro e he
      obtain ⟨D,hD,h⟩ := mem_biUnion.mp he
      have s : D ⊆ V :=
        mem_powerset.mp (mem_filter.mp (mem_powerset.mp
          (mem_filter.mp (Slots.legal σ.symm p.part)).1 hD)).1
      rw [← inter_eq_left.mpr s,inside_inter] at h
      exact (mem_inter.mp h).2
    have same : inside U ∩ internal (rename σ.symm P) = internal (rename σ.symm P) ∩ inside C := by
      rw [show inside C = _ from inside_inter U V,inter_left_comm,inter_eq_left.mpr sub']
    unfold edgeDelta F μ localBench localScore C
    rw [same,inside_size,inside_size]
    congr 1
    unfold C
    ring
  simp_rw [eq]
  rw [show (∑ σ : Equiv.Perm V, F σ.symm) = ∑ σ, F σ from
    Equiv.sum_comp (Equiv.inv (Equiv.Perm V)) F]
  refine bound.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
  have cost : ((internal P).card:ℝ) ≤ n*(b:ℝ)^2 := by exact_mod_cast internal_bound p.part p.slots
  have frac : (C.card.choose 2:ℝ) / V.card.choose 2 ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.choose_mono _ (card_le_card cv))) (by positivity)
  unfold swingBound localSwing μ localBench
  rw [zero_mul,add_zero,zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (Nat.cast_nonneg _) frac).trans cost) tn) (by positivity)

#print axioms moment_delta
end Response.Zigzag.Replica.FibreRepair.Transition
module

public import ZigzagRepairNextScore
@[expose] public section

/-! Uniform expected costs of all high-intersection witnesses. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P : Finset (Block n)} {g m : ℕ} {D θ β : ℝ}

theorem many_bound (V : Block n) (c : ℕ) (ht : 0 ≤ θ) (hp : 0 ≤ β)
    (h : Geometry n b g m D) (s : Shape P b g) :
    finiteMean (fun X => patchDensity P V c θ β X * many P b g X) ≤ 1/D := by
  have dp := h.dp
  let B := options b g
  have card : B.card ≤ (b+1)^2 := by
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_product,card_range,sq]
  have bd : (B.card:ℝ) ≤ D := le_trans (by exact_mod_cast card :
    (B.card:ℝ) ≤ ((b:ℝ)+1)^2) h.small
  have e (A : Block n) (hA : A ∈ P) (p : ℕ × ℕ) (hP : p ∈ B) :
      finiteMean (fun X => patchDensity P V c θ β X * countIn (nearSets A p.1 p.2) X) ≤ 1/D^42 := by
    obtain ⟨hh,hr,hj,hm⟩ := mem_filter.mp hP
    have hj' := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hh).1)
    exact (near_count P V c ht hp s.dis hA (s.cap A hA) _ _).trans
      (big_rate h.large h.root h.low h.dyad h.gap hr hj hj' hm)
  refine (sum_mean P (patchDensity P V c θ β)
    (fun A X => ∑ p ∈ B, countIn (nearSets A p.1 p.2) X)
    (fun A hA => sum_mean B _ (fun p => countIn (nearSets A p.1 p.2)) (e A hA))).trans ?_
  refine (mul_le_mul (Nat.cast_le.mpr s.size) (mul_le_mul_of_nonneg_right bd
    (by positivity : (0:ℝ) ≤ 1/D^42)) (by positivity) (by positivity)).trans_eq ?_
  rw [h.root]
  field_simp

theorem single_bound (V : Block n) (c : ℕ) (ht : 0 ≤ θ) (hp : 0 ≤ β)
    (h : Geometry n b g m D) (s : Shape P b g) :
    finiteMean (fun X => patchDensity P V c θ β X * single P X) ≤ 2*D^3 := by
  have dp := h.dp
  have np : 0 < (n:ℝ) := by rw [h.root]; positivity
  let p := patchDensity P V c θ β
  have e (A : Block n) (hA : A ∈ P) (j : ℕ) (hj : j ≤ A.card) (hj' : A.card ≤ j+1) :
      finiteMean (fun X => p X * countIn (nearSets A j 1) X) ≤ D^3/n :=
    (near_count P V c ht hp s.dis hA le_rfl j 1).trans (h.one_rate (s.cap _ hA) (s.gap _ hA) hj hj')
  let f (A : Block n) (X : Graph n) :=
    countIn (nearSets A A.card 1) X + countIn (nearSets A (A.card-1) 1) X
  have both (A : Block n) (hA : A ∈ P) :
      finiteMean (fun X => p X * f A X) ≤ D^3/n + D^3/n := by
    simp only [f,mul_add,finiteMean,sum_add_distrib,add_div]
    exact add_le_add (e A hA _ le_rfl (by omega)) (e A hA _ (Nat.sub_le _ _) (by omega))
  refine (sum_mean P p f both).trans ?_
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.size)
    (by positivity : 0 ≤ D^3/n+D^3/n)).trans_eq (by field_simp; ring)

#print axioms many_bound
#print axioms single_bound
end Witness

end Response.Zigzag.Replica.FibreRepair

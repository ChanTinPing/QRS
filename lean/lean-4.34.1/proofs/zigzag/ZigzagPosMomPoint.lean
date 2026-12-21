module

public import ZigzagPosMomDeviation
@[expose] public section

/-! An actual threshold test against the repair kernel is bounded
by the safe projected test plus the squared discarded fluctuation. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots Shadow
variable {n x b k f : ℕ} {V : Block n} {P : Finset (Block x)}

def fluctuation (V : Block n) (b : ℕ) (X : Graph n) :=
  (Shadow.hits (kept V b)ᶜ X-meanHits (kept V b)ᶜ)^2

def actualEvent (b K : ℕ) (z η L : ℝ) (H : Graph n) :=
  K < chi H ∧ z+3*η ≤ Y b H ∧ ¬ Shadow.excess b L H

set_option maxHeartbeats 700000 in
theorem point_error {K : ℕ} {z η L ρ : ℝ} (h : V.card = x)
    (ep : 0 < η) (cp : 0 < expected x b) (dp : 0 < expected n b)
    (gap : meanHits (kept V b)ᶜ ≤ ρ*expected n b) (shift : |z+η| * ρ ≤ η/2)
    (budget : L ≤ η/2*√(expected n b))
    (Y₀ : Finset (Label n (b+1))) (hit : (fibre Y₀).Nonempty) (X : Graph n) :
    graphTest Y₀ (actualEvent b K z η L) X ≤
      step (z+η) (Y b (project h X))*graphTest Y₀ (fun H => K < chi H) X +
        fluctuation V b X / (η^2*expected n b) := by
  have fpos : 0 ≤ fluctuation V b X / (η^2*expected n b) := by unfold fluctuation;positivity
  by_cases high : z+η ≤ Y b (project h X)
  · rw [step,ite_eq_left high,one_mul]
    refine le_trans ?_ (le_add_of_nonneg_right fpos)
    unfold graphTest
    refine sum_le_sum fun H _ => ?_
    by_cases bad : actualEvent b K z η L H
    · rw [ite_eq_left bad,ite_eq_left bad.1]
    rw [ite_eq_right bad]
    split
    · exact repairKernel_nonneg _ _ _
    exact le_rfl
  rw [step,ite_eq_right high,zero_mul,zero_add]
  by_cases good : ∃ H, repairKernel Y₀ X H ≠ 0 ∧ actualEvent b K z η L H
  · obtain ⟨H,nonzero,_,actual,no⟩ := good
    apply (graphTest_unit _ hit _ X).2.trans
    rw [le_div_iff₀ (by positivity),one_mul,fluctuation,← discarded,hits_project h,h]
    rw [count_form] at actual high
    rw [mean_gap,h] at gap
    have sub : expected x b ≤ expected n b := by
      have t : 0 ≤ meanHits (kept V b)ᶜ := by unfold meanHits;positivity
      rw [mean_gap,h] at t
      exact sub_nonneg.mp t
    have loss : ((affected Y₀ H).card:ℝ) ≤ L := by
      have u := (repairKernel_support nonzero).1
      unfold Shadow.excess at no
      rw [u] at no
      exact le_of_not_gt no
    have added : (count b H:ℝ) ≤ (count b X:ℝ)+L :=
      (show (count b H:ℝ) ≤ (count b X:ℝ)+(affected Y₀ H).card by
        exact_mod_cast Shadow.count_le nonzero).trans (add_le_add le_rfl loss)
    exact deviation ep cp dp sub gap shift budget actual (lt_of_not_ge high) added
  have zero : graphTest Y₀ (actualEvent b K z η L) X = 0 := by
    refine sum_eq_zero fun H _ => ?_
    split
    · rename_i he
      exact Classical.byContradiction fun ne => good ⟨H,ne,he⟩
    exact rfl
  exact zero.le.trans fpos

#print axioms point_error

end CountGate

end Response.Zigzag.Replica.FibreRepair

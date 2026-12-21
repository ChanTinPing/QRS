module

public import ZigzagPosMomPoint
@[expose] public section

/-! Failure on the actual conditional fibre, away from excessive
numbers of affected labels. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots Shadow
variable {n x b k f : ℕ} {V : Block n} {P : Finset (Block x)}

def Actual (G : Graph n) (x b k g r : ℕ) (z κ η L ε : ℝ) : Prop :=
  ∀ {T : Finset (Label n (b+1))} {V : Block n} (_ : V.card = x)
      {P : Finset (Block x)} {upper : Bool} {K : ℕ},
    T ⊆ seen G (b+1) → V = left T ∅ → P.card + T.card ≤ K →
    Witness.Shape P b g → Witness.Profile P b upper →
    Witness.points P = x → (topBlocks P b).card = k → Enough P b k z κ →
    (((fibre (seen G (b+1))).filter (fun H => K+r < chi H ∧ z+3*η ≤ Y b H ∧
      ¬ Shadow.excess b L H)).card:ℝ) ≤ (fibre (seen G (b+1))).card * ε

theorem fluctuation_le {ε η ρ : ℝ} (g : Cover.Good n b)
    (he : expected n (b+1) ≤ expected n b) (hs : Cover.subtotal n b 2 0 ≤ 1)
    (ep : 0 < η) (dp : 0 < expected n b)
    (gap : meanHits (kept V b)ᶜ ≤ ρ*expected n b) (cost : 2*ρ ≤ ε*η^2) :
    finiteMean (fun X => fluctuation V b X / (η^2*expected n b)) ≤ ε := by
  rw [finiteMean,← sum_div,div_right_comm,div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  refine (variance_sub g he hs _).trans ?_
  rw [mul_comm (ε*_ : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left gap (by norm_num : (0:ℝ)≤2)).trans
    (by rw [← mul_assoc,← mul_assoc ε]; exact mul_le_mul_of_nonneg_right cost dp.le)

set_option maxHeartbeats 900000 in
theorem actual_of_safe {G : Graph n} {r g : ℕ} {ε z κ η L ρ : ℝ}
    (safe : Safe (seen G (b+1)) x k g r z κ η (ε/2)) (geo : Cover.Good n b)
    (he : expected n (b+1) ≤ expected n b) (hs : Cover.subtotal n b 2 0 ≤ 1)
    (ep : 0 < η) (cp : 0 < expected x b) (dp : 0 < expected n b)
    (gap : ∀ V : Block n, V.card = x → meanHits (kept V b)ᶜ ≤ ρ*expected n b)
    (shift : |z+η| * ρ ≤ η/2) (budget : L ≤ η/2*√(expected n b))
    (cost : 2*ρ ≤ ε/2*η^2) : Actual G x b k g r z κ η L ε := by
  intro T V hv P upper K small eq money p pr pts top enough
  let Y₀ := seen G (b+1)
  have hit : (fibre Y₀).Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have s := safe hv small eq money p pr pts top enough
  have err := fluctuation_le geo he hs ep dp (gap V hv) cost
  have pt := avg_mono (point_error (K:=K+r) hv ep cp dp (gap V hv) shift budget Y₀ hit)
  rw [avg_add,graphTest_mean] at pt
  have pay := pt.trans ((add_le_add s err).trans_eq (add_halves ε))
  have pos : (0:ℝ) < (fibre Y₀).card := by exact_mod_cast card_pos.mpr hit
  rw [mul_comm _ ε]
  have eqF : (fibre Y₀).filter (fun H => K+r < chi H ∧ z+3*η ≤ Y b H ∧
      ¬ Shadow.excess b L H) = (fibre Y₀).filter (actualEvent b (K+r) z η L) := by
    ext H
    simp only [mem_filter,actualEvent]
  rw [show seen G (b+1) = Y₀ from rfl,eqF]
  exact (div_le_iff₀ pos).mp pay

#print axioms actual_of_safe

end CountGate

end Response.Zigzag.Replica.FibreRepair

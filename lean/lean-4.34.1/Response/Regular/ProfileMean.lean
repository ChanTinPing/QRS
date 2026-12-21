module

public import Response.Regular.ProfilePorts
public import Response.Regular.TapeMean
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular
variable {C V E : Type} [Fintype C] [LinearOrder C] [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {n : ℕ} {p η : ℝ} {g : FixedInput C n p}

theorem tape_partition (φ : E × Bool ≃ V × Fin (n+1)) (A : Finset (StarTape V C (n+1)))
    (μ : TapeOutcome E V C n → ℝ) :
    (∑ x ∈ A, ∑ ω ∈ tapeClass (outcomes φ A) (tapeNet φ) idSocket tapeOut x, μ ω) =
      ∑ ω ∈ outcomes φ A, μ ω := by
  simp only [tapeClass,sum_filter (s:=outcomes φ A)]
  rw [sum_comm]
  refine sum_congr rfl fun ω hω => ?_
  obtain ⟨m,e⟩ := (mem_filter.mp hω).2
  have t : slotTape (tapeNet φ ω) (idSocket ω) (tapeOut ω) = ω.2 := e
  simp [t,m]

namespace StarProfile
variable (P : StarProfile V E g η)

theorem lower_mass (φ : E × Bool ≃ V × Fin (n+1)) {x : StarTape V C (n+1)}
    (h : x ∈ typeSet V P.t) :
    (∏ v, g.law.w (x v)) ≤ ((Fintype.card E:ℝ)+1)^Fintype.card (Option C × Option C) *
      ∑ _ ∈ tapeClass (outcomes φ (typeSet V P.t)) (tapeNet φ) idSocket tapeOut x,
        plantingMass E V C (n+1) p := by
  change (∏ v, starLaw p (x v)) ≤ _
  rw [tape_star_eq φ p (P.live h),sum_const,nsmul_eq_mul,tape_card φ _ h]
  refine (div_le_div_of_nonneg_right (P.lower φ h)
    (pow_nonneg g.star_pos.le (Fintype.card V))).trans_eq ?_
  unfold shuffled plantingMass
  ring

theorem lower_mean (φ : E × Bool ≃ V × Fin (n+1)) :
    1 ≤ ((Fintype.card V:ℝ)+1)^Fintype.card (StarWord C (n+1)) *
      (exp (Fintype.card V*η) * (((Fintype.card E:ℝ)+1)^Fintype.card (Option C × Option C) *
      (q p (Fintype.card C)^Fintype.card E *
        testedMean φ (typeSet V P.t) (fun _ _ _ => True) /
        Z p (Fintype.card C) (n+1)^Fintype.card V))) := by
  have b := sum_le_sum (s:=typeSet V P.t) (fun x hx => P.lower_mass φ hx)
  rw [← mul_sum,tape_partition] at b
  have e := tape_mean φ (typeSet V P.t) (fun _ h => P.live h) (fun _ _ _ => True) p
  simp only [eventWeight,↓reduceIte] at e
  rw [e] at b
  exact (type_payment P.typ (fun x => (P.rel x).2)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left b (exp_pos _).le) (by positivity))

end StarProfile
end Response.Regular

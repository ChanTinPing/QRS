module

public import RegularDensityFibre
@[expose] public section

/-! The exact cost of the missing two-replica samples can be deducted
from an upper bound on the unscreened second moment. -/
open Filter Finset Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked SelfClass Residual

open Equiv


variable {W A X : Type} [Fintype W] [DecidableEq W] {n d : ℕ}
    (τ : (n : ℕ) → socket n d → socket n d) (rev : A → A) (port : W → Fin d → A)
    (tilt : ℕ → (W → ℕ) → ℝ)
    (ban : BanRule d W) (good : (n : ℕ) → Sample W n d → Prop)
    (nn : ∀ n h, 0 ≤ tilt n h)


private theorem average_identity {I J Y : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Fintype Y] (e : Perm I ≃ Perm J) (f g : Y × Perm J → ℝ)
    (L : Perm J → ℝ) {C R : ℝ} (hc : 0 < C) (hr : 0 < R)
    (h : ∀ s, (∑ y, (f (y,s) - g (y,s))) =
      L s * ((Fintype.card (Perm J):ℝ)⁻¹ / (R*C))) :
    C * ((∑ ω, f ω) - ∑ ω, g ω) = permAvg (fun σ => L (e σ)) / R := by
  rw [← sum_sub_distrib, Fintype.sum_prod_type, sum_comm]
  simp_rw [h]
  rw [← sum_mul, permAvg, Fintype.card_congr e, e.sum_comp L]
  have z : (Fintype.card (Perm J):ℝ) ≠ 0 := by positivity
  field_simp

set_option maxHeartbeats 400000 in
theorem rejected_exact {C R : ℝ} (hc : 0 < C) (hr : 0 < R)
    (h : Flat n d (tilt n) (R*C)) {m : ℕ} (φ : Fin m × Bool ≃ socket n d) :
    let E := law τ rev port tilt ban good nn
    C * ((∑ ω, E.weight n ω) - ∑ ω, E.kept n ω) =
      permAvg (fun σ => ((rejected τ rev port tilt ban good (φ.permCongr σ)).card : ℝ)) / R := by
  intro E
  let L := rejected τ rev port tilt ban good (n := n)
  let M := (Fintype.card (Config d n) : ℝ)
  have eq (σ : Config d n) :
      (∑ y : Fin n → W, (E.weight n (y,σ) - E.kept n (y,σ))) =
      (L σ).card * (M⁻¹ / (R*C)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    unfold L rejected
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    have mem : y ∈ retained τ rev port tilt ban good σ ↔ E.keep n (y,σ) := by
      rw [retained, mem_filter, and_iff_right (mem_univ _)]
      rfl
    simp only [mem]
    change E.weight n (y,σ) - E.kept n (y,σ) =
      if 0 < E.weight n (y,σ) ∧ ¬ E.keep n (y,σ) then _ else _
    unfold Ensemble.kept
    by_cases keep : E.keep n (y,σ)
    · simp [keep]
    simp only [keep, not_false_eq_true, and_true, ite_false, sub_zero]
    split
    · rename_i pos
      change 0 < density (τ n) rev port (tilt n) (y,σ) at pos
      change density (τ n) rev port (tilt n) (y,σ) = _
      unfold density at pos ⊢
      split at pos
      · rename_i ok
        rw [ite_eq_left ok, h _ pos.ne']
      · exact (lt_irrefl _ pos).elim
    · rename_i neg
      exact le_antisymm (le_of_not_gt neg) (E.nonneg _ _)
  exact average_identity φ.permCongr (Y := Fin n → W) (E.weight n) (E.kept n)
    (fun s => ((L s).card : ℝ)) hc hr eq

#print axioms rejected_exact
end Response.Regular.PairingLimit.Planted

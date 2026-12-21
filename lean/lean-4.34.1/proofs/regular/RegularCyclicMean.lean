module

public import RegularCyclicLength
public import RegularPairCoordinates
public import RegularPlantedAtom
public import Response.Regular.ResidualProfileLight
@[expose] public section

/-! The residual cycle count has bounded uniform mean over every eligible
star type and over mixtures with nonnegative histogram tilt. -/
open Finset Equiv Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.PairingLimit

open SelfClass Residual

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {d k : ℕ}

def cyclicConstant (k d : ℕ) : ℝ := (k:ℝ) * (4*((d:ℝ)+1)+4)

theorem cyclic_sum_on_pairs (φ : A × Bool ≃ V × Fin (d+1))
    (x : StarTape V (Fin k) (d+1)) (ok : viable x)
    (light : Light Prod.fst (join x) (wilds x) (size x)) :
    (∑ σ ∈ pairs φ x, ((cyclic Prod.fst (join x) (wilds x) (mates φ σ)).card : ℝ)) ≤
      cyclicConstant k d * (pairs φ x).card := by
  have top (i : V × Fin (d+1)) : size x i ≤ (k:ℝ) := by
    have h := card_le_univ (Twin.menu (x i.1))
    rw [Fintype.card_fin] at h
    unfold Residual.size
    exact_mod_cast h
  exact (self φ x).cycle_mean Prod.fst (join x) (size_one ok) light top
    (by positivity) (by positivity) (degree x)

variable {p η : ℝ} {g : FixedInput (Fin k) d p}

theorem cyclic_profile_sum_on_pairs (P : StarProfile V A g η)
    (φ : A × Bool ≃ V × Fin (d+1)) {x : StarTape V (Fin k) (d+1)}
    (hx : x ∈ typeSet V P.t) (N : 0 < Fintype.card V)
    (hη : η ≤ 1) (u : 0 < 1-2*p) (r : weightScale k d p ≤ 1) :
    (∑ σ ∈ pairs φ x, ((cyclic Prod.fst (join x) (wilds x) (mates φ σ)).card : ℝ)) ≤
      cyclicConstant k d * (pairs φ x).card :=
  cyclic_sum_on_pairs φ x (P.live hx) (profile_light P hx φ N hη u r)

private theorem outcome_sum_eq (φ : A × Bool ≃ V × Fin (d+1))
    (T : Finset (StarTape V (Fin k) (d+1))) (μ : TapeOutcome A V (Fin k) d → ℝ) :
    (∑ o ∈ outcomes φ T, μ o) = ∑ x ∈ T, ∑ σ ∈ pairs φ x, μ (σ,x) := by
  rw [outcomes, sum_filter, Fintype.sum_prod_type, sum_comm]
  calc
    _ = ∑ x, if x ∈ T then ∑ σ, if pairedTape φ σ x then μ (σ,x) else 0 else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases h : x ∈ T <;> simp [h]
    _ = _ := by
      rw [← sum_filter (fun x => x ∈ T), filter_mem_eq_inter, univ_inter]
      simp only [pairs, sum_filter]

theorem cyclic_profile_sum (P : StarProfile V A g η)
    (φ : A × Bool ≃ V × Fin (d+1)) (N : 0 < Fintype.card V)
    (hη : η ≤ 1) (u : 0 < 1-2*p) (r : weightScale k d p ≤ 1) :
    (∑ o ∈ outcomes φ (typeSet V P.t),
      ((cyclic Prod.fst (join o.2) (wilds o.2) (mates φ o.1)).card : ℝ)) ≤
      cyclicConstant k d * (outcomes φ (typeSet V P.t)).card := by
  rw [outcome_sum_eq]
  have card : ((outcomes φ (typeSet V P.t)).card : ℝ) =
      ∑ x ∈ typeSet V P.t, ((pairs φ x).card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      outcome_sum_eq φ (typeSet V P.t) (fun _ => 1)
  rw [card, mul_sum]
  exact sum_le_sum fun x hx => cyclic_profile_sum_on_pairs P φ hx N hη u r

theorem cyclic_profile_mean (P : StarProfile V A g η)
    (φ : A × Bool ≃ V × Fin (d+1)) (N : 0 < Fintype.card V)
    (hη : η ≤ 1) (u : 0 < 1-2*p) (r : weightScale k d p ≤ 1) :
    (∑ o ∈ outcomes φ (typeSet V P.t),
      ((cyclic Prod.fst (join o.2) (wilds o.2) (mates φ o.1)).card : ℝ)) /
      (outcomes φ (typeSet V P.t)).card ≤ cyclicConstant k d := by
  by_cases h : (outcomes φ (typeSet V P.t)).card = 0
  · rw [h, Nat.cast_zero, div_zero]
    unfold cyclicConstant
    positivity
  · have pos : (0:ℝ) < (outcomes φ (typeSet V P.t)).card := by
      exact_mod_cast Nat.pos_of_ne_zero h
    exact (div_le_iff₀ pos).mpr (cyclic_profile_sum P φ N hη u r)

namespace Planted

omit [Fintype A] [DecidableEq A] in
theorem mate_permCongr {n : ℕ} (φ : A × Bool ≃ socket n (d+1))
    (τ : socket n (d+1) → socket n (d+1))
    (hτ : ∀ a b, τ (φ (a,b)) = φ (a,!b)) (σ : Perm (A × Bool)) :
    mate τ (φ.permCongr σ) = mates φ σ := by
  funext s
  have eq (z : A × Bool) : τ (φ z) = φ (z.1,!z.2) := hτ z.1 z.2
  have inv : (φ.permCongr σ).symm = φ.permCongr σ.symm := rfl
  simp only [mate, mates, groupedNet, inv, permCongr_apply, eq, symm_apply_apply]

omit [Fintype A] [DecidableEq A] in
theorem aligned_wordLabel {n : ℕ} (φ : A × Bool ≃ socket n (d+1))
    (τ : socket n (d+1) → socket n (d+1))
    (hτ : ∀ a b, τ (φ (a,b)) = φ (a,!b)) (σ : Perm (A × Bool))
    (x : StarTape (Fin n) (Fin k) (d+1)) :
    aligned τ Prod.swap (colours wordLabel x) (φ.permCongr σ) ↔ pairedTape φ σ x := by
  rw [tape_reverse]
  unfold aligned
  rw [mate_permCongr φ τ hτ σ]
  rfl

theorem cyclic_density_bound {n : ℕ} (φ : A × Bool ≃ socket n (d+1))
    (τ : socket n (d+1) → socket n (d+1)) (hτ : ∀ a b, τ (φ (a,b)) = φ (a,!b))
    (tilt : (Word k (d+1) → ℕ) → ℝ) (nn : ∀ t, 0 ≤ tilt t)
    (support : ∀ x : StarTape (Fin n) (Fin k) (d+1), tilt (histogram x) ≠ 0 →
      viable x ∧ Light Prod.fst (join x) (wilds x) (size x)) :
    (∑ ω : Sample (Word k (d+1)) n (d+1),
      density τ Prod.swap wordLabel tilt ω * cyclicCount ω.1 (mate τ ω.2)) ≤
      cyclicConstant k d * (∑ ω : Sample (Word k (d+1)) n (d+1),
        density τ Prod.swap wordLabel tilt ω) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h : tilt (histogram x) = 0
  · simp [density, h]
  obtain ⟨ok, light⟩ := support x h
  rw [← φ.permCongr.sum_comp, ← φ.permCongr.sum_comp]
  simp only [density, aligned_wordLabel φ τ hτ, mate_permCongr φ τ hτ, ite_mul, zero_mul,
    ← sum_filter]
  rw [← mul_sum, sum_const, nsmul_eq_mul]
  change tilt (histogram x) * (∑ σ ∈ pairs φ x, ((cyclic Prod.fst (join x) (wilds x)
    (mates φ σ)).card : ℝ)) ≤ cyclicConstant k d * ((pairs φ x).card * tilt (histogram x))
  have e := mul_le_mul_of_nonneg_left (cyclic_sum_on_pairs φ x ok light) (nn (histogram x))
  simpa only [mul_assoc, mul_comm, mul_left_comm] using e

theorem cyclic_density_bound_of_fixed_point_free {n : ℕ}
    (τ : socket n (d+1) → socket n (d+1)) (turn : Function.Involutive τ) (free : ∀ s, τ s ≠ s)
    (tilt : (Word k (d+1) → ℕ) → ℝ) (nn : ∀ t, 0 ≤ tilt t)
    (support : ∀ x : StarTape (Fin n) (Fin k) (d+1), tilt (histogram x) ≠ 0 →
      viable x ∧ Light Prod.fst (join x) (wilds x) (size x)) :
    (∑ ω : Sample (Word k (d+1)) n (d+1),
      density τ Prod.swap wordLabel tilt ω * cyclicCount ω.1 (mate τ ω.2)) ≤
      cyclicConstant k d * (∑ ω : Sample (Word k (d+1)) n (d+1),
        density τ Prod.swap wordLabel tilt ω) := by
  obtain ⟨A, φ, hφ⟩ := exists_pair_coordinates τ turn free
  let : Fintype A := Fintype.ofInjective (fun a => φ (a,false))
    (fun _ _ h => congrArg Prod.fst (φ.injective h))
  exact cyclic_density_bound φ τ hφ tilt nn support

theorem cyclic_density_bound_of_profile {n : ℕ} (P : StarProfile (Fin n) A g η)
    (φ : A × Bool ≃ socket n (d+1)) (τ : socket n (d+1) → socket n (d+1))
    (hτ : ∀ a b, τ (φ (a,b)) = φ (a,!b))
    (tilt : (Word k (d+1) → ℕ) → ℝ) (nn : ∀ t, 0 ≤ tilt t)
    (support : ∀ x : StarTape (Fin n) (Fin k) (d+1), tilt (histogram x) ≠ 0 →
      x ∈ typeSet (Fin n) P.t)
    (N : 0 < n) (hη : η ≤ 1) (u : 0 < 1-2*p) (r : weightScale k d p ≤ 1) :
    (∑ ω : Sample (Word k (d+1)) n (d+1),
      density τ Prod.swap wordLabel tilt ω * cyclicCount ω.1 (mate τ ω.2)) ≤
      cyclicConstant k d * (∑ ω : Sample (Word k (d+1)) n (d+1),
        density τ Prod.swap wordLabel tilt ω) := by
  refine cyclic_density_bound φ τ hτ tilt nn fun x hx => ?_
  exact ⟨P.live (support x hx), profile_light P (support x hx) φ (by simpa) hη u r⟩

theorem density_valid {n : ℕ} (τ : socket n (d+1) → socket n (d+1))
    (tilt : (Word k (d+1) → ℕ) → ℝ)
    (support : ∀ x : StarTape (Fin n) (Fin k) (d+1), tilt (histogram x) ≠ 0 → viable x)
    (ω : Sample (Word k (d+1)) n (d+1))
    (pos : 0 < density τ Prod.swap wordLabel tilt ω) :
    viable ω.1 ∧ agrees ω.1 (mate τ ω.2) := by
  unfold density at pos
  split at pos
  · rename_i h
    exact ⟨support _ pos.ne', fun s => congrArg Prod.snd (h s)⟩
  · exact (lt_irrefl _ pos).elim

end Planted
end Response.Regular.PairingLimit

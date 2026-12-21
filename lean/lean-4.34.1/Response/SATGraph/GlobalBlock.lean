module

public import Response.SATGraph.GlobalPins
public import Response.SATGraph.LastProbe
@[expose] public section

/-!
# Using global pins for the actual attachment and one further probe

The sampling law for the pins may have a larger domain than the holes.
The same record pays for the entropy increment, the full joint law
with the latent word and the posterior of one additional old position.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {W I J A U : Type} [Fintype W] [Fintype I] [Nonempty I] [Fintype J] [Fintype U]
variable {k : ℕ} {D : ℝ} {μ : Probe.Law J} {y : J → Query W}
    {x : I × A → Query W} (cover : ∀ b, Covers μ y (uniform I) (fun i => x (i,b)) D)
    (p : A → ℝ) (hp : ∀ b, p b ∈ Set.Ioc (0:ℝ) 1)
    (T : ℕ) (q : Probe.Law W) (ε : ℝ) (hε : 0 ≤ ε)

/-- Unnormalised charge for the accepted tuple. The last parameter
records how many tests are split off, e.g. k and k+1 for a last probe. -/
def offerBill (x : I × A → Query W) (p : A → ℝ) (T : ℕ) (q : Probe.Law W) (ε D : ℝ)
    (a : Fin k → A) (l : ℕ) :=
  normalizer p a * (4*ε^3*T * (avg q (shortfall x p a) + 2*((k:ℝ)^2 / Fintype.card I)) +
    (l:ℝ) * (D + 3*T*ε^4))

section Word
variable (a : Fin k → A) (legal : (Fin k → I) → Prop)
    (hlegal : ∀ j, Function.Injective j → legal j)
    (K : W → Probe.Law (Fin k → I))
    (hK : ∀ w, Reweights (uniform _) (K w) (offer x a legal w).bit)

include cover hp hε hlegal hK

theorem covered_offer :
    4*ε^3 * scan μ y (fun t => avg (uniform _)
      (fun j => |likelihood (mix t K) (uniform _) j - surrogate x p a t j|)) T q ≤
      offerBill x p T q ε D a k := by
  have h := scan_mono μ y _ _ T q (posterior_error x a legal p hp K hK hlegal)
  rw [scan_scale,scan_add,scan_add,scan_restore,scan_const] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*ε^3)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (normalizer_pos a p hp).le
  rw [mul_add]
  apply add_le_add _ (covered_word cover a T q hε)
  exact le_of_eq (by ring)

theorem covered_probe (b : A) :
    4*ε^3 * scan μ y (fun t => avg (uniform I) (fun i => drift t K (x (i,b)))) T q ≤
      offerBill x p T q ε D a ((k+1)+k) := by
  have h := scan_mono μ y _ _ T q (fun t => drift_offer x a b t legal p hp K hK hlegal)
  rw [scan_scale,scan_add,scan_add,scan_restore,scan_const,scan_add] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*ε^3)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (normalizer_pos a p hp).le
  rw [mul_add,mul_add (4*ε^3) (scan _ _ _ _ _) _,Nat.cast_add (k+1) k,add_mul]
  apply add_le_add _ (add_le_add (covered_word cover (Fin.cons b a) T q hε)
    (covered_word cover a T q hε))
  exact le_of_eq (by ring)

end Word

variable (ν : Probe.Law U) (a : U → Fin k → A) (legal : U → (Fin k → I) → Prop)
    (hlegal : ∀ u j, Function.Injective j → legal u j)
    (K : U → W → Probe.Law (Fin k → I))
    (hK : ∀ u w, Reweights (uniform _) (K u w) (offer x (a u) (legal u) w).bit)
include cover hp hε hlegal hK

theorem global_attachments
    {C r : ℝ} (hc : (Fintype.card I:ℝ)^k ≤ C) (hc' : ∀ u, normalizer p (a u) ≤ C) (hr : 0 < r) :
    4*ε^3 * scan μ y (fun t =>
      |flatCost (mix ν (fun u => mix t (K u))) -
       avg (uniform (Fin k → I)) (fun j => cash (avg ν fun u => surrogate x p (a u) t j))|) T q ≤
    price C r * avg ν (fun u => offerBill x p T q ε D (a u) k) + 4*ε^3*T*r := by
  have hcard : (Fintype.card (Fin k → I):ℝ) ≤ C := by simpa using hc
  have hz (t : Probe.Law W) (u : U) (j : Fin k → I) :
      surrogate x p (a u) t j ∈ Set.Icc (0:ℝ) C := by
    have ha := normalizer_pos (a u) p hp
    let word := List.ofFn fun i => (j i,a u i)
    let report : I × A → Query Unit := fun e =>
      ⟨fun _ => prob t (x e),fun _ => (Pins.mem _ _).1,fun _ => (Pins.mem _ _).2⟩
    have hh : ∀ e, 0 ≤ prob t (x e) := fun e => (Pins.mem t _).1
    have hu : ∏ i, prob t (x (j i,a u i)) ≤ 1 := by
      simpa only [Observation.bundle,word,report,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
        using (Observation.bundle report word).le ()
    exact ⟨mul_nonneg ha.le (prod_nonneg (fun i _ => hh _)),
      (mul_le_of_le_one_right ha.le hu).trans (hc' u)⟩
  exact pinned_cash_mix μ y T q ν
    (fun t u => mix t (K u)) (fun t u => surrogate x p (a u) t)
    hcard hz hr (by positivity) _
    (fun u => covered_offer cover p hp T q ε hε (a u) (legal u) (hlegal u) (K u) (hK u))

theorem global_block_drift (b : A) :
    4*ε^3 * scan μ y (fun t => avg (uniform I)
        (fun i => drift t (fun w => mix ν (fun u => K u w)) (x (i,b)))) T q ≤
      avg ν (fun u => offerBill x p T q ε D (a u) ((k+1)+k)) := by
  have h (t : Probe.Law W) :
      avg (uniform I) (fun i => drift t (fun w => mix ν (fun u => K u w)) (x (i,b))) ≤
      avg ν (fun u => avg (uniform I) (fun i => drift t (K u) (x (i,b)))) := by
    rw [Probe.swap ν (uniform I)]
    exact Probe.mono _ fun i => drift_mixture t (x (i,b)) ν K
  apply (mul_le_mul_of_nonneg_left (scan_mono μ y _ _ T q h)
    (by positivity : 0 ≤ 4*ε^3)).trans
  rw [scan_avg,← Probe.scale]
  exact Probe.mono _ fun u =>
    covered_probe cover p hp T q ε hε (a u) (legal u) (hlegal u) (K u) (hK u) b

end Response.SATGraph

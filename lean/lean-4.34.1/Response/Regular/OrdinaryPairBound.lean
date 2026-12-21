module

public import Response.Regular.ProperExtensions
public import Response.Regular.SocketType
public import Response.Regular.BalancedMatrix
@[expose] public section

open Real Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular
variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]
    [DecidableEq V] [DecidableEq I] [DecidableEq C]

def colourExponent (d : ℝ) (p : Probe.Law (C × C)) :=
  entropy p + d/2 * Probe.avg p (fun a => log (legalMass p a))

theorem ordinary_pair_bound (v : I × Bool → V) (s : Finset (V → C × C))
    (p : Probe.Law (C × C)) {d : ℕ} (reg : ∀ x, histogram v x = d)
    (hs : ∀ a ∈ s, Typical V p (histogram a)) (pos : ∀ a, 0 < legalMass p a) :
    pairCount v s 0 ≤
      ((d:ℝ)*Fintype.card V+1)^Fintype.card (C × C) *
        exp (Fintype.card V * colourExponent d p) := by
  have u := proper_extensions (fun _ => ()) v s (fun _ => p) p
    (fun a h => homogeneous_joint (hs a h)) (fun a h => regular_socket_type reg (hs a h)) pos
  have e := regular_socket_card reg
  rw [Fintype.card_prod,Fintype.card_bool] at e
  push_cast at e
  rw [regular_socket_card reg,homogeneous_lines] at u
  refine u.trans_eq ?_
  unfold colourExponent
  congr 2
  linarith only [congrArg (fun t => t*Probe.avg p (fun a => log (legalMass p a))) e]

theorem balanced_pairs {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ d, MiddleBand k d →
      ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
        (v : I × Bool → V) (s : Finset (V → Fin k × Fin k))
        (p : Probe.Law (Fin k × Fin k)), (∀ x, histogram v x = d) →
        (∀ a ∈ s, Typical V p (histogram a)) →
        let x := balancedMatrix k p
        Overlap.Bistochastic x → (∃ i j, δ ≤ x i j) → (∃ i, ∀ j, x i j ≤ 1-δ) →
        pairCount v s 0 ≤
          ((d:ℝ)*Fintype.card V+1)^(k*k) * exp (Fintype.card V * (0.606/k)) := by
  filter_upwards [middle_exponent hδ hu ht,eventually_ge_atTop (3:ℕ)] with k result hk
  intro d win V I _ _ _ _ v s p reg typ x b hi lo
  have h : 2 < (k:ℝ) := by exact_mod_cast (show 2 < k by omega)
  have w := ordinary_pair_bound v s p reg typ (legal_pos h b)
  rw [Fintype.card_prod,Fintype.card_fin] at w
  unfold colourExponent at w
  rw [legal_rate (by linarith : 0 < (k:ℝ)) _ b] at w
  exact w.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (result d win x b hi lo) (Nat.cast_nonneg _))) (by positivity))

end Response.Regular

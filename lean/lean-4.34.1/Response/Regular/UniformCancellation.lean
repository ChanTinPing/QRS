module

public import Response.Regular.PortCancellation
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem star_endpoint {B Ω : Type*} [Fintype Ω] [Fintype B] [DecidableEq B] {d : ℕ}
    (c : Ω → B) (ports : Ω → Fin d → B × B) (ρ : Ω → ℝ)
    (H J : B → B → ℝ) (hard rare : B → Bool) (t : ℝ) (μ : B → ℝ) (a : B)
    (nonneg : ∀ x, 0 ≤ ρ x)
    (n : ∀ a b, 0 ≤ testFactor H J hard rare t μ a b) :
    log (localFactor c ports ρ H J hard rare t μ a) =
    log (starPath c ports ρ (testFactor H J hard rare t μ) a 1) := by
  let T := testFactor H J hard rare t μ
  let u := fiber c (fun x => ρ x * ∏ i, T (ports x i).1 (ports x i).2) a
  have s : 0 ≤ u := by
    unfold u fiber
    exact Finset.sum_nonneg fun x _ => by
      split
      · exact mul_nonneg (nonneg x) (Finset.prod_nonneg fun _ _ => n _ _)
      · exact le_rfl
  simp only [starPath,one_mul,add_sub_cancel]
  change log (positiveRatio u (fiber c ρ a)) = log (u/fiber c ρ a)
  rcases s.eq_or_lt with z | p
  · simp [positiveRatio,← z]
  · simp [positiveRatio,p]

def Cancellation (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    (∀ a b, H a b = H b a) → ∀ t : ℝ, 0 < t → t ≤ 1/2 →
    (∑ b, fiber (centres (d:=d)) (pairedLaw p) b *
      deriv (starPath (centres (d:=d)) wordPorts (pairedLaw p) (normalizedTest H p t) b) 0) = 0

theorem uniform_cancellation (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → Cancellation (Fin k) n p := by
  have w := window_transfer C (fun k n p =>
    p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧ (1-k*p)*Z p k n = Y p k n)
    (fun k n p => Cancellation (Fin k) n p) (by
      intro α f r j p hr hj g
      have h := band_of_interval hr (g.mono fun _ u => u.1)
      have fp := g.mono fun _ u => u.2
      filter_upwards [hr.eventually (eventually_ge_atTop 5),fp,
        (scaled_Z hr hj h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
        (band_scaled hr h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
        (wildcard_limit hr hj h fp).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
        (band_zero hr h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
        eventually_balanced hr hj h fp] with i k x z a m l bl
      intro ν H law pos c sym t ht hb
      simp_rw [(star_derivative _ _ _ _ _).deriv]
      have u : 5 ≤ (r i:ℝ) := by exact_mod_cast k
      have v : 0 < (r i:ℝ) := by linarith
      refine port_cancellation ht hb ?_ ?_ ?_ (pos_of_mul_pos_right a v.le) ?_ l ?_ law pos c sym
      all_goals rw [Fintype.card_fin]
      · exact u
      · exact x
      · exact pos_of_mul_pos_right z v.le
      · exact sub_pos.mp (pos_of_mul_pos_right m v.le)
      · exact bl)
  exact w.mono fun _ v n p h b g => v n p h ⟨b,g⟩

end Response.Regular

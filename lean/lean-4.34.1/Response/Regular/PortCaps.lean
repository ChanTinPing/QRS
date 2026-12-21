module

public import Response.Regular.HardInput
public import Response.Regular.PortCell
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def PortCaps (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p : ℝ) : Prop :=
  HardInputBound C d p ∧
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    ∀ a b, H a b ≤ 8/(Fintype.card C:ℝ)^2

theorem finite_caps {C : Type*} [Fintype C] [DecidableEq C] {k d : ℕ} {p : ℝ}
    (card : Fintype.card C = k)
    (hk : 5 ≤ (k:ℝ)) (l : 4 ≤ log k)
    (hp : 0 ≤ p) (small : k*p ≤ 1) (soft : 1-k*p ≤ 2/k)
    (fp : (1-k*p)*Z p k d = Y p k d) (hz : 0 < Z p k d)
    (hq : 1/2 ≤ q p k)
    (den : 1/(2*k:ℝ) ≤ Z p k (d+1))
    (low : k*log k ≤ ((d+1:ℕ):ℝ)) (high : ((d+1:ℕ):ℝ) ≤ 3*k*log k) :
    PortCaps C d p := by
  subst k
  exact ⟨hard_input_bound rfl hk l hp small soft den low high,
    fun _ _ law pos c => port_cell_bound fp hz hp small soft (by linarith) hq law pos c⟩

theorem uniform_caps (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → PortCaps (Fin k) n p := by
  have w := window_transfer C (fun k n p =>
    p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧ (1-k*p)*Z p k n = Y p k n)
    (fun k n p => PortCaps (Fin k) n p) (by
      intro α f r j p hr hj g
      have h := band_of_interval hr (g.mono fun _ u => u.1)
      have fp := g.mono fun _ u => u.2
      have a := wildcard_limit hr hj h fp
      have y := plus_one_window hr hj
      have b := degree_ratio hr y
      filter_upwards [hr.eventually (eventually_ge_atTop 5),fp,
        (log_grows hr).eventually (eventually_ge_atTop 4),
        (scaled_Z hr hj h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
        (scaled_Z hr y h).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
        (band_scaled hr h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
        a.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
        a.eventually (gt_mem_nhds (by norm_num : (1:ℝ)/2<2)),
        (q_limit hr h).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
        b.eventually (lt_mem_nhds (by norm_num : (1:ℝ)<2)),
        b.eventually (gt_mem_nhds (by norm_num : (2:ℝ)<3))]
        with i k x l z z' a m w q₀ b c
      have u : 5 ≤ (r i:ℝ) := by exact_mod_cast k
      have v : 0 < (r i:ℝ) := by linarith
      have hl : 0 < log (r i) := by linarith
      refine finite_caps (Fintype.card_fin _) u l (pos_of_mul_pos_right a v.le).le
        (sub_pos.mp (pos_of_mul_pos_right m v.le)).le ?_ x (pos_of_mul_pos_right z v.le)
        q₀.le ?_ ?_ ?_
      · rw [le_div_iff₀ v]
        linarith only [w]
      · rw [div_le_iff₀ (by positivity)]
        linarith only [z']
      · rw [lt_div_iff₀ (by positivity)] at b
        linarith only [b]
      · rw [div_lt_iff₀ (by positivity)] at c
        linarith only [c])
  exact w.mono fun _ v n p h b g => v n p h ⟨b,g⟩

end Response.Regular

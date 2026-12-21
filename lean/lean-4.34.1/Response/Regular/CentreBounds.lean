module

public import Response.Regular.CentreEnergy
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def CentreBounds (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    let J := tensor (C:=C) (q p (Fintype.card C)) p
    let r := fiber centres ν
    let μ := fiber (centres (d:=d)) (pairedLaw p)
    (∑ a, r a * rowError H J a) ≤ 2*gapEnergy H J ∧
    (∑ a, (μ a + r a) * rowError H J a) ≤
      6*gapEnergy H J + 6*∑ a, cost (r a) (μ a)

theorem centre_bounds {C : Type*} [Fintype C] [DecidableEq C] {k d : ℕ} {p : ℝ}
    (card : Fintype.card C = k)
    (hk : 5 ≤ (k:ℝ)) (hd : 4*(k:ℝ) ≤ ((d+1:ℕ):ℝ))
    (hp : 0 < p) (small : k*p < 1) (hl : p < 1)
    (hz : 0 < Z p k (d+1))
    (bl : Balanced k (d+1) p)
    (kcap : (q p k/(1-p)^2)^2 ≤ 2) :
    CentreBounds C d p := by
  subst k
  intro ν H law pos c J r μ
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have hq : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have j := tensor_range (C:=C) hp.le hl hq.le
  refine centre_energy law pos hd (fun a b => (j a b).1)
    (fun a b => (j a b).2.1.trans kcap) (coupling_sum c hz) ?_
  intro a
  have e : 0 < pairPort p a :=
    mul_pos (port_pos hp hl small _) (port_pos hp hl small _)
  have u := e.trans_le (paired_balance h bl hz a).2.1
  exact pos_of_mul_pos_right u (by norm_num)

theorem uniform_centre_energy (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → CentreBounds (Fin k) n p := by
  have w := window_transfer C (fun k n p =>
    p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) ∧ (1-k*p)*Z p k n = Y p k n)
    (fun k n p => CentreBounds (Fin k) n p) (by
      intro α f r j p hr hj g
      have h := band_of_interval hr (g.mono fun _ u => u.1)
      have fp := g.mono fun _ u => u.2
      have y := plus_one_window hr hj
      filter_upwards [hr.eventually (eventually_ge_atTop 5),
        (log_grows hr).eventually (eventually_ge_atTop 4),
        (scaled_Z hr y h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
        (band_scaled hr h).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
        (wildcard_limit hr hj h fp).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
        (band_zero hr h).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
        eventually_balanced hr hj h fp,
        (kernel_cap_limit hr h).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
        (degree_ratio hr y).eventually (lt_mem_nhds (by norm_num : (1:ℝ)<2))]
        with i k l z a m v bl cap t
      have u : 5 ≤ (r i:ℝ) := by exact_mod_cast k
      have h' : 0 < (r i:ℝ) := by linarith
      have j' : 0 < log (r i) := by linarith
      refine centre_bounds (Fintype.card_fin _) u ?_ (pos_of_mul_pos_right a h'.le)
        (sub_pos.mp (pos_of_mul_pos_right m h'.le)) v (pos_of_mul_pos_right z h'.le) bl cap.le
      rw [lt_div_iff₀ (by positivity)] at t
      nlinarith only [l,t,h'])
  exact w.mono fun _ v n p h b g => v n p h ⟨b,g⟩

end Response.Regular

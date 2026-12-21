module

public import Response.Regular.CapCorrection
public import Response.Regular.PortCaps
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def softCut (k : ℕ) := log ((k:ℝ)-1)^10 / ((k:ℝ)-1)

theorem soft_cut_large {k : ℕ} (hk : 2 ≤ (k:ℝ)) (l : 4 ≤ log k) :
    16/(k:ℝ) ≤ softCut k := by
  have p : 0 < (k:ℝ) := by linarith
  have u : 0 < (k:ℝ)-1 := by linarith
  have g : log k - log 2 ≤ log ((k:ℝ)-1) := by
    rw [← log_div p.ne' (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  have r : 2 ≤ log ((k:ℝ)-1) := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) r 10
  unfold softCut
  rw [div_le_div_iff₀ p u]
  nlinarith only [mul_le_mul_of_nonneg_right h p.le,p]

def CapsReady (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    let k := Fintype.card C
    let J := tensor (C:=C) (q p k) p
    ∀ a b, CapReady (H a b) (productTable J (out H) a b)
      (out H a * softCut k) (out H b * softCut k)

theorem joint_caps {C : Type*} [Fintype C] [DecidableEq C] {k d : ℕ} {p : ℝ}
    (card : Fintype.card C = k)
    (hk : 5 ≤ (k:ℝ)) (l : 4 ≤ log k)
    (hp : 0 < p) (small : k*p < 1) (hl : p < 1)
    (fp : (1-k*p)*Z p k d = Y p k d) (hz : 0 < Z p k d)
    (bl : Balanced k (d+1) p)
    (kcap : (q p k/(1-p)^2)^2 ≤ 2)
    (caps : PortCaps C d p) : CapsReady C d p := by
  subst k
  intro ν H law pos c k J a b
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have hq : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have m := tensor_range hp.le hl hq.le a b
  have n := table_pos law (by positivity) pos
  have v := out_nn n
  have r (x : Labels C) : out H x ≤ 2/k :=
    (Finset.single_le_sum (f:=fun j => out H (x.1,j)) (fun _ _ => v _)
      (Finset.mem_univ x.2)).trans ((word_margins fp hz law c x.1).1.trans_le
        (port_bounds h bl x.1))
  exact ready_of_bounds (n a b) m.1 (v a) (v b) h (soft_cut_large (by linarith) l)
    (m.2.1.trans kcap) (r a) (r b) (caps.2 ν H law pos c a b)

end Response.Regular

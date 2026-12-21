module

public import Response.Regular.PinCost
public import Response.Regular.CappedCriterion
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

def StarBounds (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p t : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    (∀ a b, H a b = H b a) →
    let J := tensor (C:=C) (q p (Fintype.card C)) p
    let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
    let F := starPath (centres (d:=d)) wordPorts (pairedLaw p) T
    ∀ a, 0 < fiber centres ν a →
      F a 0 = 1 ∧ 0 < F a 1 ∧
      ∃ z ∈ Set.Ioo (0:ℝ) 1, log (F a 1) - deriv (F a) 0 ≤
        256*(Fintype.card C:ℝ)^(pairDegree a)*pinCost p d T a z

theorem star_bounds {C : Type*} [Fintype C] [DecidableEq C] {d k : ℕ}
    (card : Fintype.card C = k) {p t : ℝ} (ht : 0 < t) (hb : t ≤ 1/2)
    (hk : 5 ≤ (k:ℝ))
    (fp : (1-k*p)*Z p k d = Y p k d) (hz : 0 < Z p k d)
    (hp : 0 < p) (small : k*p < 1) (hl : p < 1) (bl : Balanced k (d+1) p)
    (floor : 1/2 ≤ q p k) (caps : CapsReady C d p)
    (zm : 1/2 ≤ k*Z p k (d+1)) (dec : (k:ℝ)^2*(1-p)^(d+1) ≤ 2) :
    StarBounds C d p t := by
  subst k
  intro ν H law pos c sym J T F a ha
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have hq : 0 < q p (Fintype.card C) := by linarith
  have valid : 0 < Z p (Fintype.card C) (d+1) := by rw [valid_step fp]; exact mul_pos hq hz
  have n : 0 < ((d+1:ℕ):ℝ) := by positivity
  have j := tensor_range (C:=C) hp.le hl hq.le
  have vport := valid_ports fp hz (sub_pos.mpr hl).ne' hq.ne'
  have fl (a b : Labels C) (x : 0 < H a b) : 1/4 ≤ J a b := by
    rcases (j a b).2.2 with z' | g'
    · exact (x.ne' (table_support law vport (paired_positive hp small valid) n
        (by rw [z',zero_mul]))).elim
    · exact le_trans (by nlinarith only [floor]) g'
  have s : PortSupport H J (pairPort p) :=
    ⟨table_pos law n pos,sym,fun a b => (j a b).1,tensor_sym _ _,fl,
      fun a => mul_pos (port_pos hp hl small _) (port_pos hp hl small _)⟩
  have ready := caps ν H law pos c
  have g := capped_budget ht hb sym s.js ready
  have margin := word_margins fp hz law c
  have np := table_unit law n (coupling_sum c valid)
  have avail := compatible_output (out_nn s.hx) np hk hq hl bl
    (fun i => (margin i).1) (fun i => (margin i).2)
  have ordinary (a) (e : tinyRow H a = false) : 0 < out H a := by
    have u : 0 < tiny (Fintype.card C) := by
      have w : 0 < (Fintype.card C:ℝ)-1 := by linarith
      unfold tiny
      positivity
    exact u.trans_le (le_of_not_gt (of_decide_eq_false e))
  have norm := budget_norm_pos s g ordinary avail
  obtain ⟨f,u⟩ := capped_endpoints centres law n pos (paired_positive hp small valid) s g norm ha
  exact ⟨f,u,pin_cost_bound (sub_pos.mpr hl).ne' hq.ne' T a
    (pin_scale_bound a hl bl h zm dec) f u⟩

end Response.Regular

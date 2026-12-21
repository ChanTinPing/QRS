module

public import Response.Regular.BudgetCancel
public import Response.Regular.BudgetUnique
public import Response.Regular.CappedTable
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

/-- Warning II (1) conditional only on the weighted local estimate for
the concrete directional test, after imposing the original hypotheses. -/
def CappedCriterion (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p η t : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    (∀ a b, H a b = H b a) →
    (∀ i j : C, fiber centres ν (some i,some j) ≤ η/((Fintype.card C:ℝ)-1)) →
    let K := tensor (C:=C) (q p (Fintype.card C)) p
    (∑ x, cost (ν x) (pairedLaw p x)) ≤
      ((d+1:ℕ):ℝ)/2 * ∑ a, ∑ b, cost (H a b) (productTable K (pairPort p) a b) →
    let M := cappedTable H K t
    let T := budgetFactor M H K (pairPort p) (tinyRow H)
    let G := budgetLocal (centres (d:=d)) wordPorts (pairedLaw p) M H K (pairPort p) (tinyRow H)
    let F := starPath (centres (d:=d)) wordPorts (pairedLaw p) T
    (∀ a, (∑ b, K a b * pairPort p b * T a b) = 1) ∧
    (∀ a, log (G a) = log (F a 1)) ∧
    (∑ a, fiber (centres (d:=d)) (pairedLaw p) a * deriv (F a) 0) = 0 ∧
    (budgetEstimate centres wordPorts ν (pairedLaw p) (cappedTable H K t) H K (pairPort p) (tinyRow H) t →
    ν = pairedLaw p)

theorem specialize_capped {C : Type*} [Fintype C] [DecidableEq C] {d k : ℕ}
    (card : Fintype.card C = k) {p η t : ℝ} (he : 0 < η) (ht : 0 < t) (hb : t ≤ 1/2)
    (hk : 5 ≤ (k:ℝ)) (large : 1 ≤ log k)
    (fp : (1-k*p)*Z p k d = Y p k d) (hz : 0 < Z p k d)
    (hp : 0 < p) (small : k*p < 1) (hl : p < 1)
    (bl : Balanced k (d+1) p)
    (floor : 1/2 ≤ q p k) (kcap : (q p k/(1-p)^2)^2 ≤ 2)
    (comparison : PortComparison C d p)
    (squares : PortSquares C d p η)
    (ready : ScaleReady k (d+1) η t) (caps : CapsReady C d p) :
    CappedCriterion C d p η t := by
  subst k
  intro ν H law pos c sym cutoff K feasible M T G F
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have u : 0 < log (Fintype.card C) := by linarith
  have hq : 0 < q p (Fintype.card C) := by linarith
  have z : 0 < Z p (Fintype.card C) (d+1) := by rw [valid_step fp]; exact mul_pos hq hz
  have n : 0 < ((d+1:ℕ):ℝ) := by positivity
  have hm := paired_balance h bl z
  have j := tensor_range (C:=C) hp.le hl hq.le
  have g := comparison ν H law pos c feasible
  obtain ⟨_,m,b⟩ := squares ν H law pos c
  have a := (le_abs_self _).trans (m.trans (mul_le_mul_of_nonneg_left (b cutoff)
    (by norm_num : (0:ℝ) ≤ 2)))
  rw [← mul_assoc,← mul_assoc,show (2:ℝ)*4=8 by norm_num] at a
  have v : 0 < minimumMass (Fintype.card C) := by unfold minimumMass; positivity
  have ref (a : Labels C) : 0 < fiber (centres (d:=d)) (pairedLaw p) a := by
    have w := lt_of_lt_of_le v ((hm a).1.trans (hm a).2.1)
    linarith only [w]
  have vport := valid_ports fp hz (sub_pos.mpr hl).ne' hq.ne'
  have fl (a b : Labels C) (x : 0 < H a b) : 1/4 ≤ K a b := by
    rcases (j a b).2.2 with z' | g'
    · exact (x.ne' (table_support law vport (paired_positive hp small z) n
        (by rw [z',zero_mul]))).elim
    · exact le_trans (by nlinarith only [floor]) g'
  have s : PortSupport H K (pairPort p) :=
    ⟨table_pos law n pos,sym,fun a b => (j a b).1,tensor_sym _ _,fl,
      fun a => v.trans_le (hm a).1⟩
  have g' := capped_budget ht hb sym s.js (caps ν H law pos c)
  have margin := word_margins fp hz law c
  have np := coupling_sum c z
  have avail := compatible_output (out_nn s.hx) (table_unit law n np) hk hq hl bl
    (fun i => (margin i).1) (fun i => (margin i).2)
  have ordinary (a) (e : tinyRow H a = false) : 0 < out H a := by
    have u : 0 < tiny (Fintype.card C) := by
      have w : 0 < (Fintype.card C:ℝ)-1 := by linarith
      unfold tiny
      positivity
    exact u.trans_le (le_of_not_gt (of_decide_eq_false e))
  have low (a) (e : tinyRow H a = true) : out H a ≤ rareCut (Fintype.card C) :=
    le_trans (le_of_lt (of_decide_eq_true e)) (tiny_le hk)
  have norm := budget_norm_pos s g' ordinary avail
  refine ⟨budget_normalized norm,?_,?_,?_⟩
  · exact fun a => budget_endpoint centres wordPorts (pairedLaw p) a
      (fun x => (paired_positive hp small z x).le)
      (fun i j => div_nonneg (budget_nonneg s g' i j) (norm i).le)
  · exact budget_cancel centres ref vport (tensor_unit (sub_pos.mpr hl).ne' hq.ne') norm
  intro star
  exact budget_unique (A:=8*cellScale (Fintype.card C) η)
    (τ:=rareCut (Fintype.card C)) centres s ht (by unfold rareCut; positivity) v
    (cutoff_scale hk) (fun a => (hm a).1) (fun a b => (j a b).2.1.trans kcap)
    low g' norm law pos (paired_positive hp small z) ref np
    (coupling_sum (independent_coupling z) z) vport n (by unfold cellScale; positivity)
    g a star ready.1 ready.2 feasible

end Response.Regular

module

public import Response.Regular.WordCosts
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem finite_word_costs {C : Type*} [Fintype C] [DecidableEq C] {k d : ℕ} {p : ℝ}
    (card : Fintype.card C = k) (hk : 5 ≤ (k:ℝ)) (hl : 4 ≤ log k)
    (hd : 4*(k:ℝ) ≤ ((d+1:ℕ):ℝ)) (hp : 0 < p) (small : k*p < 1) (lt : p < 1)
    (fp : (1-k*p)*Z p k d = Y p k d) (hz : 0 < Z p k d)
    (bl : Balanced k (d+1) p)
    (kcap : (q p k/(1-p)^2)^2 ≤ 2)
    (comparison : PortComparison C d p) (squares : PortSquares C d p 1) :
    WordCosts C d p := by
  subst k
  intro ν H law pos c k J r μ E V feasible
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have hq : 0 < q p (Fintype.card C) := by unfold q; nlinarith
  have z : 0 < Z p (Fintype.card C) (d+1) := by rw [valid_step fp]; exact mul_pos hq hz
  have n : 0 < ((d+1:ℕ):ℝ) := by positivity
  have j := tensor_range (C:=C) hp.le lt hq.le
  have np := coupling_sum c z
  have cp := independent_coupling (C:=C) (d:=d) z
  have v := valid_ports fp hz (sub_pos.mpr lt).ne' hq.ne'
  have w := paired_positive hp small z
  have nq := coupling_sum cp z
  have m := centre_margins h hd fp hz bl law pos c
  have m' := centre_margins h hd fp hz bl v (fun x => (w x).le) cp
  have e := table_pos law n pos
  have cap (a b) : J a b ≤ 2 := (j a b).2.1.trans kcap
  have g := row_error_bound e (fun a b => (j a b).1) cap (table_unit law n np)
  have rn (a) : 0 ≤ r a := Finset.sum_nonneg fun _ _ => by split; exact pos _; exact le_rfl
  have mn (a) : 0 < μ a := lt_of_lt_of_le (by positivity) (centre_floor h bl z a)
  have em := centre_energy law pos hd (fun a b => (j a b).1) cap np mn
  have total (p : TwoWords C d → ℝ) (t : ∑ x, p x = 1) : ∑ b, fiber centres p b = 1 := by
    simpa using (integrate_fiber centres p (fun _ => 1)).symm.trans (by simpa using t)
  have a : 0 ≤ gapEnergy H J := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have b := Finset.sum_nonneg (s:=Finset.univ) fun i _ => cost_nonneg (rn i) (mn i)
  have u (a : Labels C) : 0 < pairPort p a :=
    mul_pos (port_pos hp lt small _) (port_pos hp lt small _)
  have y := Finset.sum_nonneg (s:=Finset.univ) fun i _ => cost_nonneg (out_nn e i) (u i)
  have q := square_price_bound h hl (by linarith : (Fintype.card C:ℝ) ≤ ((d+1:ℕ):ℝ))
    (by linarith) a b y (comparison ν H law pos c feasible) (squares ν H law pos c).1
  refine ⟨rn,mn,soft_weight rn (m.1 none) (m.2 none),em.1,?_⟩
  exact row_costs r μ E (by linarith : 1 ≤ (Fintype.card C:ℝ))
    (show 0 ≤ squarePrice p H from mul_nonneg h.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    q.1 (add_nonneg b (mul_nonneg n.le a)) rn (fun i => (mn i).le) (total ν np)
    (total _ nq) (centre_floor h bl z) m.1 m.2 m'.1 m'.2 g (em.1.trans q.2.1) (em.2.trans q.2.2)

end Response.Regular

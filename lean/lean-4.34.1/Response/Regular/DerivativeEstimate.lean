module

public import Response.Regular.TransferBound
public import Response.Regular.CappedCriterion
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

def DerivativeEstimate (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p t A : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    (∀ a b, H a b = H b a) →
    let J := tensor (C:=C) (q p (Fintype.card C)) p
    let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
    let E := rowError H J
    let V := basicSize (squarePrice p H) E
    let k := (Fintype.card C:ℝ)
    let z := reciprocalRoot k
    ∀ a, |deriv (starPath (centres (d:=d)) wordPorts (pairedLaw p) T a) 0| ≤
      derivativeBase A k*z*V a + derivativeBase A k*z^2*maskSize z V a + derivativeCap A k*E a

theorem derivative_estimate {C : Type*} [Fintype C] [DecidableEq C] {d k : ℕ}
    (card : Fintype.card C = k) {p t A : ℝ} (ha : 20000000 ≤ A) (ht : 0 < t) (hb : t ≤ 1/2)
    (hk : 16 ≤ (k:ℝ)) (large : 4 ≤ log k) (dtop : ((d+1:ℕ):ℝ) ≤ 4*k*log k)
    (fp : (1-k*p)*Z p k d = Y p k d) (hz : 0 < Z p k d)
    (hp : 0 < p) (small : k*p < 1) (hl : p < 1) (bl : Balanced k (d+1) p)
    (floor : 1/2 ≤ q p k) (kcap : (q p k/(1-p)^2)^2 ≤ 2) (caps : CapsReady C d p) :
    DerivativeEstimate C d p t A := by
  subst k
  intro ν H law pos c sym J T E V k z a
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have hq : 0 < q p (Fintype.card C) := by linarith
  have valid : 0 < Z p (Fintype.card C) (d+1) := by rw [valid_step fp]; exact mul_pos hq hz
  have hy : 0 < Y p (Fintype.card C) d := fp ▸ mul_pos (sub_pos.mpr small) hz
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
  have avail := compatible_output (out_nn s.hx) np (by linarith) hq hl bl
    (fun i => (margin i).1) (fun i => (margin i).2)
  have ordinary (a) (e : tinyRow H a = false) : 0 < out H a := by
    have u : 0 < tiny (Fintype.card C) := by
      have w : 0 < (Fintype.card C:ℝ)-1 := by linarith
      unfold tiny
      positivity
    exact u.trans_le (le_of_not_gt (of_decide_eq_false e))
  have norm := budget_norm_pos s g ordinary avail
  have zero (b) : ∑ i, rowShift p T b i = 0 := by
    unfold rowShift T
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,tensor_unit (sub_pos.mpr hl).ne' hq.ne']
    exact sub_eq_zero.mpr (budget_normalized norm b)
  have err := row_error_bound s.hx s.jp (fun a b => (j a b).2.1.trans kcap) np
  have ev (a) : E a ≤ 2*V a := by
    have pr : 0 ≤ squarePrice p H := by unfold squarePrice; positivity
    have u : √(E a) ≤ V a := sqrt_le_sqrt (le_add_of_nonneg_left pr)
    have e : 0 ≤ E a ∧ E a ≤ 3 := err a
    nlinarith [e.1,e.2,sq_sqrt e.1,sqrt_nonneg (E a)]
  obtain ⟨wn,we,cut⟩ := line_epsilon (by linarith) large
  have pb := port_bounds h bl
  have ls := soft_lines hp.le hl floor kcap ht hb hk wn we cut np
    (fun i => (margin i).1) (fun i => (margin i).2) pb s ready
  have ub (b : Labels C) : pairPort p b ≤ 4/k^2 := by
    refine (mul_le_mul (pb b.1) (pb b.2) (port_pos hp hl small _).le (by positivity)).trans_eq ?_
    unfold k
    rw [div_mul_div_comm,sq]
    ring
  obtain ⟨b1,b2⟩ := switch_bound (by exact_mod_cast (show 2 ≤ (Fintype.card C:ℝ) by linarith))
    hp.le small.le hy
  rw [transfer_deriv fp hz hy (sub_pos.mpr hl).ne' hq.ne']
  exact transfer_bound a ha (fun _ => sqrt_nonneg _) (fun i => (err i).1) ev zero ls
    (by linarith) large n.le dtop b1 b2 (fun b => (s.mp b).le) ub (centre_floor h bl valid a)

end Response.Regular

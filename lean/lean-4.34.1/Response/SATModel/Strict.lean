module

public import Response.SATModel.ArmGain
@[expose] public section

/-!
From a single regular stationary zero to a strict upper bound, including
the usual proper-clause models. We use the *same* prior above the zero.
No continuity, differentiability, or uniqueness of the stationary branch
is needed in this theorem.
-/
noncomputable section
namespace Response.SATModel
open Finset Real Filter Upper
open scoped BigOperators Topology
open ER (Law)

/-- A certificate at one density. This does not assert existence and does not
silently include a statement about the random finite formula. -/
structure ZeroAt (b : ℝ) (P : Law) : Prop where
  nonneg : 0 ≤ b
  regular : SAT.Regular P
  nonzero : 0 < moment P 1
  stationary : SAT.scalar (3*b/2) P = P
  score : trial b P = 0

namespace ZeroAt
variable {a b c : ℝ} {P : Law} {m : ℕ → ℕ}

theorem edge_pos (h : ZeroAt b P) : 0 < edgePrice P := by
  have h0 : 0 < moment P (0+1)^3 / ((0:ℕ)+1:ℝ) := by
    simpa using pow_pos h.nonzero 3
  exact h0.trans_le ((edge_sum h.regular).summable.le_tsum 0 (fun j _ =>
    div_nonneg (pow_nonneg (moment_mem P _).1 _) (by positivity)))

theorem above (h : ZeroAt b P) (hc : b < c) (hc' : c ≤ b + 1/6) : 0 < trial c P := by
  let t := 3*(c-b)/2
  have ht : 0 < t := by unfold t; linarith
  have ht' : t ≤ 1/4 := by unfold t; linarith
  have he : 2/3 < exp (-t) := by linarith [add_one_le_exp (-t)]
  have hv := vertex_ascent h.regular (by linarith [h.nonneg]) ht.le h.stationary
  rw [show 3*b/2+t = 3*c/2 by unfold t; ring] at hv
  have hz := h.score
  unfold trial at hz ⊢
  have hu := mul_lt_mul_of_pos_left he (mul_pos ht h.edge_pos)
  unfold t at hu hv
  linarith only [hz,hv,hu]

theorem linear (h : ZeroAt b P) (ha : b < a)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, r*n ≤ fixedMean n (m n) := by
  let c := min ((b+a)/2) (b+1/6)
  have hc : b < c := lt_min (by linarith) (by linarith)
  have hd : c < a := (min_le_left _ _).trans_lt (by linarith)
  have h0 := h.nonneg.trans hc.le
  obtain ⟨r,hr,hh⟩ := positive_density h0 (floor_density h0) h.regular
    (h.above hc (min_le_right _ _))
  refine ⟨r,hr,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0,hm.eventually (lt_mem_nhds hd)] with n hn h' h''
  have hp : 0 < (n:ℝ) := by exact_mod_cast h'
  have hk : ⌊c*n⌋₊ ≤ m n := Nat.floor_le_of_le ((lt_div_iff₀ hp).mp h'').le
  exact hn.trans (fixedMean_order h' hk).1

theorem strict_upper (h : ZeroAt b P) (ha : b < a)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a)) :
    ∃ r k : ℝ, 0 < r ∧ 0 < k ∧ ∀ᶠ n in atTop,
      scarce n (m n) r ≤ exp (-k*n) ∧
      ∀ u, properScarce u n (m n) r ≤ exp (-k*n + 8*(a+1)) :=
  violation_gap (h.nonneg.trans ha.le) hm (h.linear ha hm)

theorem unsat (h : ZeroAt b P) (ha : b < a)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a)) :
    Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) ∧
    ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 0) :=
  vanishing (h.nonneg.trans ha.le) hm (h.linear ha hm)

end ZeroAt

/-- The two laws on proper clauses and the unconditioned independent model.
The energy hypothesis is at the boundary; the SAT conclusion is not. -/
theorem strict_sides {a b : ℝ} {P : Law} {m : ℕ → ℕ}
    (h : ZeroAt b P) (hb : b < 8) (hz : Tendsto (fun n => energy n b) atTop (𝓝 0))
    (ha : 0 ≤ a) (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a)) :
    (a < b → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 1) ∧
      ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 1)) ∧
    (b < a → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) ∧
      ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 0)) :=
  ⟨fun hab => ⟨strict_lower ha hab hb hm hz,proper_lower ha hab hb hm hz⟩,
    fun hba => h.unsat hba hm⟩

#print axioms ZeroAt.strict_upper
#print axioms strict_sides

end Response.SATModel

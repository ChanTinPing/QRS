module

public import Response.SATModel.Proper
public import Response.SATModel.Trial
public import Response.SATGraph.Transfer
@[expose] public section

/-!
A strictly positive trial rules out even assignments with a sufficiently
small linear number of violated clauses. Concentration is needed only under
the original product law, not under a tilted or a conditioned distribution.
-/
noncomputable section
namespace Response.SATModel.Upper
open Finset Real Filter SATGraph
open scoped BigOperators Topology Classical

variable {n m : ℕ} {D c α : ℝ}

def scarce (n m : ℕ) (c : ℝ) : ℝ :=
  𝔼 F : Formula n m, test ((opt F:ℝ) ≤ c*n)

def properScarce (u : Bool) (n m : ℕ) (c : ℝ) : ℝ :=
  (𝔼 F : Formula n m, test (admissible u F ∧ (opt F:ℝ) ≤ c*n)) / conditionMass u n m

theorem scarce_bound (hn : 0 < n) (hc : 0 < c) (hD : 0 < D)
    (hm : (m:ℝ) ≤ D*n) (hf : 2*c*n ≤ fixedMean n m) :
    scarce n m c ≤ exp (-(2*c^2/D) * n) := by
  let : NeZero n := ⟨hn.ne'⟩
  let t := 4*c/D
  have ht : 0 < t := by unfold t; positivity
  let f (F : Formula n m) := (-1:ℝ) * (opt F:ℝ)
  have hosc : Osc f := by
    intro i F G h
    have hl : (opt G:ℝ) ≤ opt F + (1:ℝ) := by
      exact_mod_cast replace_clause G F i (fun j hj => (h j hj).symm)
    unfold f
    linarith
  have hp := product_pressure f hosc ht.le
  rw [avg_flat,avg_flat] at hp
  have he : (𝔼 F, f F) = -fixedMean n m := by
    unfold f fixedMean
    rw [← mul_expect,neg_one_mul]
  rw [he] at hp
  have hb (F : Formula n m) :
      test ((opt F:ℝ) ≤ c*n) ≤ exp (t*(c*n)) * exp (t*f F) := by
    rw [← exp_add]
    by_cases h : (opt F:ℝ) ≤ c*n
    · rw [show test ((opt F:ℝ) ≤ c*n) = 1 by simp [test,h]]
      apply one_le_exp_iff.mpr
      rw [← mul_add]
      exact mul_nonneg ht.le (by unfold f; linarith)
    · rw [show test ((opt F:ℝ) ≤ c*n) = 0 by simp [test,h]]
      exact (exp_pos _).le
  refine (expect_le_expect fun F _ => hb F).trans ?_
  rw [← mul_expect]
  apply (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans
  rw [← exp_add]
  apply exp_le_exp.mpr
  have h0 : t*(c*n) + (t*(-(2*c*n))+D*n*t^2/8) = -(2*c^2/D)*n := by
    unfold t
    field_simp
    ring
  rw [← h0]
  linarith only [mul_le_mul_of_nonneg_left hf ht.le,
    mul_le_mul_of_nonneg_right hm (sq_nonneg t)]

theorem proper_scarce_bound (hn : 216 ≤ n) (hc : 0 < c) (hD : 0 < D)
    (hm : (m:ℝ) ≤ D*n) (hh : 27*m ≤ n^2) (hf : 2*c*n ≤ fixedMean n m) (u : Bool) :
    properScarce u n m c ≤ exp (-(2*c^2/D) * n + 8*D) := by
  have he : (𝔼 F : Formula n m, test (admissible u F ∧ (opt F:ℝ) ≤ c*n)) ≤ scarce n m c := by
    apply expect_le_expect
    intro F _
    by_cases h : admissible u F
    · simp [test,h]
    · simp [test,h]
      split <;> norm_num
  rw [show -(2*c^2/D) * n + 8*D = -(2*c^2/D) * n - (-8*D) by ring,exp_sub]
  exact div_le_div₀ (exp_pos _).le (he.trans (scarce_bound (by omega) hc hD hm hf))
    (exp_pos _) (conditionMass_pos hn hh hm u)

theorem violation_gap (hα : 0 ≤ α) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 α))
    (hp : ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, d*n ≤ fixedMean n (m n)) :
    ∃ c k : ℝ, 0 < c ∧ 0 < k ∧ ∀ᶠ n in atTop,
      scarce n (m n) c ≤ exp (-k*n) ∧
      ∀ u, properScarce u n (m n) c ≤ exp (-k*n + 8*(α+1)) := by
  obtain ⟨d,hd,hf⟩ := hp
  refine ⟨d/2,2*(d/2)^2/(α+1),by positivity,by positivity,?_⟩
  have h0 : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hf,eventually_ge_atTop 216,hm.eventually (gt_mem_nhds (lt_add_one α)),
    h0.eventually (eventually_ge_atTop (27*(α+1)))] with n h hn hm' h'
  have hn' : 0 < n := by omega
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn'
  have ha := ((div_lt_iff₀ hx).mp hm').le
  have hb : 27*(m n:ℝ) ≤ (n:ℝ)^2 := by
    linarith only [ha,mul_le_mul_of_nonneg_right h' hx.le]
  have hd' : 2 * (d/2) * n ≤ fixedMean n (m n) := by linarith only [h]
  exact ⟨scarce_bound hn' (by positivity) (by positivity) ha hd',
    proper_scarce_bound hn (by positivity) (by positivity) ha (by exact_mod_cast hb) hd'⟩

theorem vanishing (hα : 0 ≤ α) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 α))
    (hp : ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, d*n ≤ fixedMean n (m n)) :
    Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) ∧
    ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 0) := by
  obtain ⟨c,k,hc,hk,h⟩ := violation_gap hα hm hp
  have hv : Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) := by
    have ha : Tendsto (fun n : ℕ => exp (-k*n)) atTop (𝓝 0) := by
      exact tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hk))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
    · filter_upwards [eventually_gt_atTop 0] with n hn
      let : NeZero n := ⟨hn.ne'⟩
      exact (fixedSat_mem _).1
    filter_upwards [h] with n h'
    refine le_trans ?_ h'.1
    apply expect_le_expect
    intro F _
    by_cases he : opt F = 0
    · simp [test,he,mul_nonneg hc.le (Nat.cast_nonneg n)]
    simpa [he] using (test_mem ((opt F:ℝ) ≤ c*n)).1
  exact ⟨hv,fun u => proper_transfer hm u (.inl rfl) hv⟩

theorem positive_trial (hα : 0 ≤ α) {m : ℕ → ℕ} {P : ER.Law}
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 α))
    (hP : SAT.Regular P) (h : 0 < trial α P) :
    Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) ∧
    ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 0) :=
  vanishing hα hm (positive_density hα hm hP h)

#print axioms violation_gap
#print axioms positive_trial

end Response.SATModel.Upper

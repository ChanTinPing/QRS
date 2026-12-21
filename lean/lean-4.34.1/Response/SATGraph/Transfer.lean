module

public import Response.SATGraph.Pressure
public import Response.ER.Empirical
@[expose] public section

/-!
# From the hidden construction to a bound on ordinary formulas

The reference is the product law on ordered clauses (all literal slots
sampled with replacement). The comparison law is **any** law on the same
observable formulas. It may forget words and internal randomness. We use
the entropy of this marginal, not the entropy of a particular encoding.
-/

open scoped Classical BigOperators
open Real Fintype Finset Response.ER Response.ER.Probe Response.SATModel
noncomputable section
namespace Response.SATGraph

variable {X : Type} [Fintype X] [Nonempty X]

/-- Relative entropy against the uniform law on the displayed alphabet. -/
def flatCost (q : Probe.Law X) := log (Fintype.card X) - Profile.entropy q

private theorem pointwise_gibbs (a x : ℝ) (ha : 0 ≤ a) :
    a * (x - log a + 1) ≤ exp x := by
  rcases ha.eq_or_lt with h|h
  · simp [← h, (exp_pos x).le]
  calc
    _ ≤ a * exp (x - log a) := mul_le_mul_of_nonneg_left (add_one_le_exp _) ha
    _ = _ := by rw [exp_sub, exp_log h, mul_div_cancel₀ _ h.ne']

/-- The finite variational inequality, also for q with zero atoms. -/
theorem flat_gibbs (q : Probe.Law X) (f : X → ℝ) {b : ℝ}
    (h : avg (uniform X) (fun x => exp (f x)) ≤ exp b) :
    avg q f ≤ b + flatCost q := by
  let a := log (Fintype.card X) + b
  have h1 : ∑ x, q.w x * (f x - a - log (q.w x) + 1) ≤
      ∑ x, exp (f x - a) :=
    sum_le_sum fun i _ => pointwise_gibbs (q.w i) (f i - a) (q.nonneg i)
  have h2 : ∑ x, exp (f x - a) ≤ 1 := by
    have hc : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
    simp only [exp_sub, ← sum_div]
    rw [div_le_iff₀ (exp_pos _), one_mul, show a = _ from rfl, exp_add, exp_log hc]
    simp only [avg,uniform, ← mul_sum] at h
    exact (inv_mul_le_iff₀ hc).mp h
  have hz := h1.trans h2
  simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    q.total, one_mul] at hz
  unfold flatCost Profile.entropy avg
  unfold a at hz
  linarith

theorem flatCost_nonneg (q : Probe.Law X) : 0 ≤ flatCost q := by
  simpa using flat_gibbs q (fun _ => 0) (b := 0) (by simp)

theorem tilt_bound {m : ℕ} (q : Probe.Law (Fin m → X)) (f : (Fin m → X) → ℝ)
    (hf : Osc f) {t : ℝ} (ht : 0 ≤ t) :
    t * (avg q f - avg (uniform _) f) ≤ m * t^2 / 8 + flatCost q := by
  have h := flat_gibbs q _ (product_pressure f hf ht)
  rw [Probe.scale] at h
  linarith

/-- The product entropy-transport bound, with the sharp coefficient 2.
In the empty product case the two means agree. -/
theorem transport_sq {m : ℕ} (q : Probe.Law (Fin m → X)) (f : (Fin m → X) → ℝ)
    (hf : Osc f) :
    2 * (max 0 (avg q f - avg (uniform _) f))^2 ≤ m * flatCost q := by
  by_cases hm : m = 0
  · subst m
    let u : Fin 0 → X := Fin.elim0
    have h : f = fun _ => f u := funext fun z => congrArg f (Subsingleton.elim z u)
    rw [h]
    simp
  have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  let d := avg q f - avg (uniform _) f
  by_cases hd : d ≤ 0
  · rw [max_eq_left hd]
    simpa using mul_nonneg hm'.le (flatCost_nonneg q)
  rw [max_eq_right (le_of_not_ge hd)]
  have hp := lt_of_not_ge hd
  have h := tilt_bound q f hf (t := 4*d/m) (by positivity)
  change 4*d/m * d ≤ (m:ℝ) * (4*d/m)^2/8 + flatCost q at h
  change 2*d^2 ≤ _
  field_simp at h
  linarith

variable {n m : ℕ}

theorem replace_clause (F G : Formula n m) (i : Fin m) (h : ∀ j, j ≠ i → F j = G j) :
    opt F ≤ opt G + 1 := by
  obtain ⟨σ,e⟩ := exists_opt G
  rw [e]
  apply (opt_le F σ).trans
  let bad (H : Formula n m) := univ.filter fun j => ∀ l, σ (H j l).1 ≠ (H j l).2
  have sub : bad F ⊆ insert i (bad G) := by
    intro j hj
    by_cases e : j = i
    · exact mem_insert.mpr (.inl e)
    · refine mem_insert.mpr (.inr ?_)
      simp only [bad,mem_filter,mem_univ,true_and] at hj ⊢
      rw [← h j e]
      exact hj
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

/-- No asymptotics or a.e. qualification: q may depend on the entire
formula and on any observed matching used to produce it. -/
theorem formula_transport (hn : 0 < n) (q : Probe.Law (Formula n m)) :
    2 * (max 0 (fixedMean n m - avg q (fun F => (opt F : ℝ))))^2 ≤ m * flatCost q := by
  let : NeZero n := ⟨hn.ne'⟩
  let f (F : Formula n m) := (opt F : ℝ)
  have hf : Osc (fun F => (-1 : ℝ) * f F) := by
    intro i F G h
    have h' : f G ≤ f F + 1 := by
      unfold f
      exact_mod_cast replace_clause G F i (fun j hj => (h j hj).symm)
    linarith
  have h := transport_sq q _ hf
  rw [Probe.scale, Probe.scale, avg_flat] at h
  rw [show -1 * avg q f - -1 * (𝔼 F, f F) = fixedMean n m - avg q f by
    unfold fixedMean f; ring] at h
  exact h

theorem formula_density (hn : 0 < n) (q : Probe.Law (Formula n m)) :
    fixedMean n m / n ≤ avg q (fun F => (opt F : ℝ)) / n +
      √((m:ℝ) / n * (flatCost q / n) / 2) := by
  rw [← sub_le_iff_le_add', ← sub_div]
  let x := fixedMean n m - avg q (fun F => (opt F : ℝ))
  have h := formula_transport hn q
  have h' : (max 0 x)^2 ≤ m * flatCost q / 2 := by unfold x; linarith
  have nn : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (div_le_div_of_nonneg_right (le_max_right 0 x) nn.le).trans
  apply Real.le_sqrt_of_sq_le
  rw [div_pow]
  exact (div_le_div_of_nonneg_right h' (sq_nonneg (n:ℝ))).trans_eq (by ring)

open Filter
open scoped Topology

/-- A diagonal witness is enough. The law is on *formulas*, so its budget
does not count any entropy saved by keeping a hidden labelling. -/
structure Planting (α Ψ : ℝ) where
  N : ℕ → ℕ
  M : ℕ → ℕ
  law : ∀ i, Probe.Law (Formula (N i) (M i))
  rate : ℕ → ℝ
  growing : Tendsto N atTop atTop
  density : Tendsto (fun i => (M i:ℝ) / N i) atTop (𝓝 α)
  soft : Tendsto (fun i => avg (law i) (fun F => (opt F : ℝ)) / N i) atTop (𝓝 0)
  entropy : ∀ᶠ i in atTop, flatCost (law i) / N i ≤ rate i
  price : Tendsto rate atTop (𝓝 Ψ)

/-- The finite transport inequality and the clock estimate give the
coefficient of (4) on the true Poisson energy, along any convergent diagonal. -/
theorem Planting.bound {α Ψ e : ℝ} (W : Planting α Ψ) (hα : 0 ≤ α)
    (he : Tendsto (fun i => energy (W.N i) α) atTop (𝓝 e)) :
    e ≤ √(α * Ψ / 2) := by
  have hu := (tendsto_energy_iff hα W.growing W.density).mp he
  have hv := W.soft.add ((W.density.mul W.price).div_const 2).sqrt
  rw [zero_add] at hv
  refine le_of_tendsto_of_tendsto hu hv ?_
  filter_upwards [W.entropy, W.growing.eventually (eventually_gt_atTop 0)] with i hi hn
  have h := formula_density hn (W.law i)
  apply h.trans
  exact add_le_add le_rfl (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (by positivity)) (by norm_num)))

theorem Planting.energy_le {α Ψ e : ℝ} (W : Planting α Ψ) (hα : 0 ≤ α)
    (he : Tendsto (fun n => energy n α) atTop (𝓝 e)) :
    e ≤ √(α * Ψ / 2) :=
  W.bound hα (he.comp W.growing)

/-- At zero price even the existence of an energy limit is not needed
to transfer the diagonal witness to the ordinary formulas. -/
theorem Planting.zero_diagonal {α : ℝ} (W : Planting α 0) :
    Tendsto (fun i => fixedMean (W.N i) (W.M i) / W.N i) atTop (𝓝 0) := by
  have hv := W.soft.add ((W.density.mul W.price).div_const 2).sqrt
  simp only [mul_zero, zero_div, Real.sqrt_zero, add_zero] at hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ))) hv
  · exact Eventually.of_forall fun _ => div_nonneg (fixedMean_nonneg _ _) (Nat.cast_nonneg _)
  filter_upwards [W.entropy, W.growing.eventually (eventually_gt_atTop 0)] with i hi hn
  exact (formula_density hn (W.law i)).trans (add_le_add le_rfl (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by positivity)) (by norm_num))))

end Response.SATGraph

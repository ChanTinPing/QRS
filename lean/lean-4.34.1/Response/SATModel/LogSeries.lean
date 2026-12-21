module

public import Response.SATModel.Concentration
public import Response.SATSign.InverseBudget
@[expose] public section

/-!
Translate the moment objective into the ordinary logarithmic site and edge
costs, including the possible singular endpoint. At a site, the first arm
alone pays the integrability budget even if the second arm shrinks.
-/
noncomputable section
namespace Response.SATModel.Upper
open MeasureTheory Real Filter
open ER (Law UnitInterval)
open SAT (armPrior Input independent W)

variable {P : Law} {d : ℝ}

theorem log_series {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f g : Y → ℝ}
    (hf : Measurable f) (hg : Integrable (fun y => (g y)⁻¹) μ)
    (hm : ∀ᵐ y ∂μ, 0 < g y ∧ 0 ≤ f y ∧ g y ≤ 1 - f y) :
    Integrable (fun y => -log (1-f y)) μ ∧
    HasSum (fun j : ℕ => (∫ y, (f y)^(j+1) ∂μ) / ((j:ℝ)+1))
      (∫ y, -log (1-f y) ∂μ) := by
  have hfi : Integrable (fun y => (1-f y)⁻¹) μ := by
    apply hg.mono' (by fun_prop)
    filter_upwards [hm] with y h
    rw [norm_of_nonneg (inv_nonneg.mpr (h.1.le.trans h.2.2))]
    simpa only [one_div] using one_div_le_one_div_of_le h.1 h.2.2
  constructor
  · apply hfi.mono' ((measurable_const.sub hf).log.neg.aestronglyMeasurable)
    filter_upwards [hm] with y h
    have h0 := h.1.trans_le h.2.2
    have h1 := log_le_sub_one_of_pos (inv_pos.mpr h0)
    rw [log_inv] at h1
    change ‖-log (1-f y)‖ ≤ (1-f y)⁻¹
    rw [norm_of_nonneg (neg_nonneg.mpr (log_nonpos h0.le (sub_le_self _ h.2.1)))]
    linarith
  let F := fun (j : ℕ) (y : Y) => (f y)^(j+1) / ((j:ℝ)+1)
  have he : HasSum (fun j => ∫ y, F j y ∂μ) (∫ y, -log (1-f y) ∂μ) := by
    apply hasSum_integral_of_dominated_convergence (F := F) (fun j y => (f y)^j)
    · intro j
      unfold F
      fun_prop
    · intro j
      filter_upwards [hm] with y h
      have h1 := h.2.1
      have h2 : f y ≤ 1 := by linarith [h.1,h.2.2]
      unfold F
      rw [norm_of_nonneg (div_nonneg (pow_nonneg h1 _) (by positivity))]
      exact (div_le_self (pow_nonneg h1 _) (by simp)).trans
        (pow_le_pow_of_le_one h1 h2 (Nat.le_succ _))
    · filter_upwards [hm] with y h
      exact summable_geometric_of_lt_one h.2.1 (by linarith [h.1,h.2.2])
    · apply hfi.congr
      filter_upwards [hm] with y h
      exact (tsum_geometric_of_lt_one h.2.1 (by linarith [h.1,h.2.2])).symm
    · filter_upwards [hm] with y h
      exact hasSum_pow_div_log_of_abs_lt_one
        ((abs_of_nonneg h.2.1).trans_lt (by linarith [h.1,h.2.2]))
  simpa only [F,integral_div] using he

theorem edge_integral (hP : SAT.Regular P) :
    edgePrice P = ∫ x : UnitInterval × Input,
      -log (SAT.clause x.1.val x.2.1.val x.2.2.val) ∂P.toMeasure.prod (independent P P) := by
  let f := fun x : UnitInterval × Input => x.1.val*x.2.1.val*x.2.2.val
  have hi := hP.2.comp_fst (independent P P)
  have hp : ∀ᵐ x : UnitInterval × Input ∂P.toMeasure.prod (independent P P), x.1.val < 1 :=
    Measure.quasiMeasurePreserving_fst.ae hP.1
  have hs := (log_series (f := f) (g := fun x => 1-x.1.val) (by unfold f; fun_prop) hi (by
    filter_upwards [hp] with x h
    have h1 := unit_mul x.1.property x.2.1.property
    refine ⟨sub_pos.mpr h,(unit_mul h1 x.2.2.property).1,sub_le_sub_left ?_ _⟩
    exact (mul_le_of_le_one_right h1.1 x.2.2.property.2).trans
      (mul_le_of_le_one_right x.1.property.1 x.2.1.property.2))).2
  apply (edge_sum hP).unique
  apply hs.congr_fun
  intro j
  let g := fun x : UnitInterval => x.val^(j+1)
  have hf (x : UnitInterval × Input) : f x^(j+1) = g x.1 * (g x.2.1 * g x.2.2) := by
    unfold f g
    rw [mul_pow,mul_pow,mul_assoc]
  simp_rw [hf]
  rw [integral_prod_mul g (fun p : Input => g p.1 * g p.2),independent,
    integral_prod_mul g g]
  change moment P (j+1)^3 / _ = (moment P (j+1) * (moment P (j+1) * moment P (j+1))) / _
  ring

theorem vertex_series (hP : SAT.Regular P) (hd : 0 ≤ d) :
    Integrable (fun p : Input => -log (W p.1.val p.2.val))
       (independent (armPrior d P) (armPrior d P)) ∧
    HasSum (fun j : ℕ => miss d P (j+1)^2 / (j+1))
      (∫ p : Input, -log (W p.1.val p.2.val) ∂independent (armPrior d P) (armPrior d P)) := by
  let Q := armPrior d P
  let f := fun p : Input => (1-p.1.val)*(1-p.2.val)
  have hi := (SATSign.armPrior_inv hP hd).1.comp_fst Q.toMeasure
  have hp : ∀ᵐ x : Input ∂independent Q Q, 0 < x.1.val :=
    Measure.quasiMeasurePreserving_fst.ae (SATSign.positive_arm hP d)
  have hs := log_series (f := f) (g := fun x => x.1.val) (by unfold f; fun_prop) hi (by
    filter_upwards [hp] with p h
    have h1 := sub_nonneg.mpr p.1.property.2
    have h2 := sub_nonneg.mpr p.2.property.2
    refine ⟨h,mul_nonneg h1 h2,?_⟩
    unfold f
    linarith [mul_le_of_le_one_right h1 (sub_le_self 1 p.2.property.1)])
  have he (p : Input) : 1 - f p = W p.1.val p.2.val := by unfold f W; ring
  simp_rw [he] at hs
  refine ⟨hs.1,hs.2.congr_fun fun j => ?_⟩
  let g := fun x : UnitInterval => (1-x.val)^(j+1)
  simp_rw [f,mul_pow]
  rw [integral_prod_mul g g,sq]
  rfl

theorem vertex_integral (hP : SAT.Regular P) (hd : 0 ≤ d) :
    vertexPrice d P = ∫ p : Input, -log (W p.1.val p.2.val)
      ∂independent (armPrior d P) (armPrior d P) :=
  (vertex_series hP hd).2.tsum_eq

theorem vertex_sum (hP : SAT.Regular P) (hd : 0 ≤ d) :
    HasSum (fun j : ℕ => miss d P (j+1)^2 / (j+1)) (vertexPrice d P) :=
  (vertex_series hP hd).2.summable.hasSum

#print axioms vertex_integral
#print axioms edge_integral

end Response.SATModel.Upper

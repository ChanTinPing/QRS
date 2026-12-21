module

public import Response.SATModel.LogSeries
@[expose] public section

/-!
Spend an independent batch of warnings on just one of the two signs.
The variation is measured on the *old* scalar law. No differentiability
of a curve of fixed points is required.
-/
noncomputable section
namespace Response.SATModel.Upper
open MeasureTheory Real Finset Filter
open ER (Law UnitInterval)
open SAT (armPrior priorBranch Input independent W update)
open SATSign (pairMoment armPrior_power)

variable {P : Law} {d h : ℝ}

theorem one_batch (hh : 0 ≤ h) (P : Law) (s : ℕ) :
    h * exp (-h) * moment P s ^ 2 ≤ miss h P s := by
  let f := fun x : UnitInterval => (1-x.val)^s
  have hs := SAT.poisson_sum h (priorBranch P) (SAT.compact_int (v := f) (by unfold f; fun_prop))
  rw [max_eq_left hh] at hs
  have he : (∫ x, f x ∂(priorBranch P 1).toMeasure) = moment P s ^ 2 := by
    have heq : ∀ j, moment (priorBranch P 1) j = pairMoment P j := by
      intro j
      exact (SATSign.priorBranch_power P j 1).trans (pow_one _)
    let g := fun p : Input => (p.1.val*p.2.val)^s
    have hp : (∫ p, g p ∂independent P P) = moment P s ^ 2 := by
      simp only [g,mul_pow,independent]
      rw [integral_prod_mul (fun u : UnitInterval => u.val^s)
        (fun u : UnitInterval => u.val^s),sq]
      rfl
    have hg (p : Input) : g p = (1-SAT.stay p)^s := by simp [g,SAT.stay]
    rw [← hp]
    simp_rw [hg,f,complement_pow]
    rw [integral_finsetSum _ (fun j _ => SAT.compact_int (by fun_prop)),
      integral_finsetSum _ (fun j _ => SAT.compact_int (by unfold SAT.stay; fun_prop))]
    apply sum_congr rfl
    intro j _
    rw [integral_const_mul,integral_const_mul]
    exact congrArg (fun x => coeff2 s j * x) (heq j)
  have ht := hs.summable.sum_le_tsum {1} (fun i _ => mul_nonneg (ER.mass_nonneg hh i)
    (integral_nonneg fun x => pow_nonneg (sub_nonneg.mpr x.property.2) s))
  rw [hs.tsum_eq,sum_singleton,he,ER.poissonMass] at ht
  apply le_trans _ ht
  norm_num
  exact le_of_eq (by ring)

abbrev Batch := Input × UnitInterval

abbrev batchLaw (d h : ℝ) (P : Law) : Measure Batch :=
  (independent (armPrior d P) (armPrior d P)).prod (armPrior h P).toMeasure

def mixed (z : Batch) := (1-z.1.1.val)*(1-z.1.2.val*z.2.val)

def addCost (z : Batch) := update z.1.1.val z.1.2.val * (1-z.2.val)

theorem product_moment (hd : 0 ≤ d) (hh : 0 ≤ h) (P : Law) (j : ℕ) :
    moment (armPrior (d+h) P) j = moment (armPrior d P) j * moment (armPrior h P) j := by
  change SATSign.lawMoment _ _ = SATSign.lawMoment _ _ * SATSign.lawMoment _ _
  rw [armPrior_power (add_nonneg hd hh),armPrior_power hd,armPrior_power hh,add_mul,exp_add]

theorem mixed_moment (hd : 0 ≤ d) (hh : 0 ≤ h) (P : Law) (s : ℕ) :
    (∫ z, mixed z ^ s ∂batchLaw d h P) = miss d P s * miss (d+h) P s := by
  let g := fun x : UnitInterval => (1-x.val)^s
  let f := fun j (p : Input) => g p.1 * p.2.val^j
  let k := fun (j : ℕ) (x : UnitInterval) => coeff2 s j*x.val^j
  have he (z : Batch) :
      mixed z ^ s = ∑ j ∈ range (s+1), f j z.1 * k j z.2 := by
    rw [mixed,mul_pow,complement_pow s (z.1.2.val*z.2.val),mul_sum]
    apply sum_congr rfl
    intro j _
    unfold f g k
    rw [mul_pow]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => SAT.compact_int (by unfold f k g; fun_prop)),
    miss_formula (d+h),mul_sum]
  apply sum_congr rfl
  intro j _
  rw [batchLaw,integral_prod_mul (f j) (k j),product_moment hd hh]
  unfold f independent k
  rw [integral_prod_mul g (fun x : UnitInterval => x.val^j),integral_const_mul]
  unfold moment miss g
  ring

theorem gain_moment (d h : ℝ) (P : Law) (s : ℕ) :
    (∫ z, addCost z ^ s ∂batchLaw d h P) = moment (SAT.scalar d P) s * miss h P s := by
  simp_rw [batchLaw,addCost,mul_pow]
  rw [integral_prod_mul (fun p : Input => update p.1.val p.2.val ^ s)
    (fun x : UnitInterval => (1-x.val)^s),moment_scalar]
  rfl

theorem old_lower (p : Input) (hp : 0 < p.1.val) :
    update p.1.val p.2.val ≤ 1-p.1.val := by
  have h := SAT.W_pos hp p.2.property.1 p.2.property.2
  apply (div_le_iff₀ h).mpr
  exact mul_le_mul_of_nonneg_left (show p.2.val ≤ W p.1.val p.2.val from by
    unfold W
    linarith [mul_le_of_le_one_right hp.le p.2.property.2]) (sub_nonneg.mpr p.1.property.2)

theorem split_cost (z : Batch) (hp : 0 < z.1.1.val) :
    -log (1-mixed z) = -log (W z.1.1.val z.1.2.val) + -log (1-addCost z) := by
  have hm : 1 - mixed z = W z.1.1.val z.1.2.val * (1-addCost z) := by
    have h := SAT.at_port z.1.1.property z.1.2.property.1 (1-z.2.val) 1
    rw [mul_one,sub_sub_cancel] at h
    rw [show 1-mixed z = W z.1.1.val (z.1.2.val*z.2.val) by unfold mixed W; ring,h]
    simp [SAT.clause,addCost]
  have hh : addCost z ≤ 1-z.1.1.val :=
    (mul_le_of_le_one_right (SAT.report z.1.1 z.1.2).property.1
      (sub_le_self 1 z.2.property.1)).trans (old_lower z.1 hp)
  rw [hm,log_mul (SAT.W_pos hp z.1.2.property.1 z.1.2.property.2).ne'
    (by linarith : 1 - addCost z ≠ 0)]
  ring

def gain (d h : ℝ) (P : Law) := ∫ z, -log (1-addCost z) ∂batchLaw d h P

theorem gain_formula (hP : SAT.Regular P) (hd : 0 ≤ d) (hh : 0 ≤ h) :
    HasSum (fun j : ℕ => moment (SAT.scalar d P) (j+1) * miss h P (j+1) / (j+1)) (gain d h P) ∧
    HasSum (fun j : ℕ => miss d P (j+1) * miss (d+h) P (j+1) / (j+1))
      (vertexPrice d P + gain d h P) := by
  let M := armPrior d P
  let ν := independent M M
  let σ := (armPrior h P).toMeasure
  have hp : ∀ᵐ x : Input ∂ν, 0 < x.1.val :=
    Measure.quasiMeasurePreserving_fst.ae (SATSign.positive_arm hP d)
  have hp' : ∀ᵐ z ∂batchLaw d h P, 0 < z.1.1.val :=
    Measure.quasiMeasurePreserving_fst.ae hp
  have hi : Integrable (fun z => (z.1.1.val)⁻¹) (batchLaw d h P) :=
    ((SATSign.armPrior_inv hP hd).1.comp_fst M.toMeasure).comp_fst σ
  have hg := log_series (f := addCost) (g := fun z => z.1.1.val)
    (by unfold addCost update W SAT.force; fun_prop) hi (by
      filter_upwards [hp'] with z hz
      have he := (SAT.report z.1.1 z.1.2).property.1
      have hl : addCost z ≤ 1-z.1.1.val :=
        (mul_le_of_le_one_right he (sub_le_self 1 z.2.property.1)).trans (old_lower z.1 hz)
      exact ⟨hz,mul_nonneg he (sub_nonneg.mpr z.2.property.2),by linarith⟩)
  have hv := log_series (f := mixed) (g := fun z => z.1.1.val)
    (by unfold mixed; fun_prop) hi (by
      filter_upwards [hp'] with z hz
      have h1 := sub_nonneg.mpr z.1.1.property.2
      have h2 := unit_mul z.1.2.property z.2.property
      have hl : mixed z ≤ 1-z.1.1.val := mul_le_of_le_one_right h1 (sub_le_self 1 h2.1)
      exact ⟨hz,mul_nonneg h1 (sub_nonneg.mpr h2.2),by linarith⟩)
  have he : (∫ z, -log (1-mixed z) ∂batchLaw d h P) = vertexPrice d P + gain d h P := by
    let f := fun p : Input => -log (W p.1.val p.2.val)
    have hi' : Integrable (fun z : Batch => f z.1) (batchLaw d h P) :=
      (vertex_series hP hd).1.comp_fst σ
    have ha : (fun z => -log (1-mixed z)) =ᵐ[batchLaw d h P] fun z =>
        f z.1 + -log (1-addCost z) := by
      filter_upwards [hp'] with z hz
      exact split_cost z hz
    rw [integral_congr_ae ha,integral_add hi' hg.1,batchLaw,integral_fun_fst f,
      vertex_integral hP hd]
    simp only [probReal_univ,one_smul]
    rfl
  constructor
  · exact hg.2.congr_fun fun j => by rw [gain_moment]
  rw [← he]
  exact hv.2.congr_fun fun j => by rw [mixed_moment hd hh]

def shiftSquare (d h : ℝ) (P : Law) :=
  ∑' j : ℕ, (miss (d+h) P (j+1) - miss d P (j+1))^2 / (j+1)

theorem vertex_shift (hP : SAT.Regular P) (hd : 0 ≤ d) (hh : 0 ≤ h) :
    vertexPrice (d+h) P - vertexPrice d P = 2*gain d h P + shiftSquare d h P := by
  have he := ((vertex_sum hP (add_nonneg hd hh)).add (vertex_sum hP hd)).sub
    (((gain_formula hP hd hh).2).mul_left 2)
  have hs : shiftSquare d h P = vertexPrice (d+h) P + vertexPrice d P -
      2 * (vertexPrice d P + gain d h P) := by
    exact (he.congr_fun (g := fun j : ℕ =>
      (miss (d+h) P (j+1) - miss d P (j+1))^2 / (j+1)) (fun j => by ring)).tsum_eq
  linarith

theorem vertex_ascent (hP : SAT.Regular P) (hd : 0 ≤ d) (hh : 0 ≤ h)
    (hstat : SAT.scalar d P = P) :
    2*h*exp (-h) * edgePrice P ≤ vertexPrice (d+h) P - vertexPrice d P := by
  have hg := (gain_formula hP hd hh).1
  rw [hstat] at hg
  have he : (h * exp (-h)) * edgePrice P ≤ gain d h P := by
    apply hasSum_le _ ((edge_sum hP).mul_left _) hg
    intro j
    have hl := mul_le_mul_of_nonneg_left (one_batch hh P (j+1)) (moment_mem P (j+1)).1
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hl]
  have hs : 0 ≤ shiftSquare d h P := tsum_nonneg (fun j =>
    div_nonneg (sq_nonneg _) (by positivity))
  rw [vertex_shift hP hd hh]
  linarith

#print axioms vertex_shift
#print axioms vertex_ascent

end Response.SATModel.Upper

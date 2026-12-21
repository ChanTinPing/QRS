module

public import Response.ER.Inclusion
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Prokhorov
@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section
namespace Response.ER

variable {k : ℕ}
theorem mass_total {d : ℝ} (hd : 0 ≤ d) : HasSum (poissonMass d) 1 :=
  hasSum_one_poissonMeasure ⟨d,hd⟩

theorem mass_mean {d : ℝ} (hd : 0 ≤ d) :
    HasSum (fun n => poissonMass d n * (n:ℝ)) d := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  have h := (mass_total hd).mul_left d
  rw [mul_one] at h
  apply h.congr_fun
  intro n
  simp only [poissonMass, Nat.factorial_succ,Nat.cast_mul, Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

theorem inputs_mem {j : ℕ} (u : Fin j → UnitInterval) :
    ∀ x ∈ inputs u, 0 ≤ x ∧ x ≤ 1 := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (u i).property

theorem base_pos (hk : 2 ≤ k) : 0 < 1-1/(k:ℝ) := by
  have : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ) < k)).mpr (by linarith))

theorem z_pos (hk : 2 ≤ k) {j : ℕ} (u : Fin j → UnitInterval) :
    0 < Z k (inputs u) :=
  lt_of_lt_of_le (pow_pos (base_pos hk) _) (lower hk _ (inputs_mem u))

theorem log_bound (hk : 2 ≤ k) {j : ℕ} (u : Fin j → UnitInterval) :
    ‖log (Z k (inputs u))‖ ≤ j * (-log (1-1/(k:ℝ))) := by
  have h := log_le_log (pow_pos (base_pos hk) _) (lower hk _ (inputs_mem u))
  rw [log_pow,inputs,List.length_ofFn] at h
  rw [norm_eq_abs,abs_of_nonpos (log_nonpos (z_pos hk u).le (bounds hk _ (inputs_mem u)).2.2)]
  unfold inputs
  linarith

theorem continuous_Z (hk : 2 ≤ k) (j : ℕ) :
    Continuous (fun u : Fin j → UnitInterval => Z k (inputs u)) := by
  simp only [inclusion_exclusion hk,acgVertex,avoiding,inputs,List.map_ofFn,List.prod_ofFn,
    Function.comp_apply]
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  refine continuous_finsetProd
    (f := fun x (a : Fin j → UnitInterval) =>
      1 - ((i+1 : ℕ) : ℝ) * (1 - (a x : ℝ)) / k)
    (Finset.univ : Finset (Fin j)) ?_
  intro l _
  fun_prop

theorem continuous_vertex (hk : 2 ≤ k) (j : ℕ) :
    Continuous (fun P : Law => ∫ u, log (Z k (inputs u)) ∂(listLaw P j)) := by
  have h : Continuous (fun P : Law => ProbabilityMeasure.pi
      (α := fun _ : Fin j => UnitInterval) (fun _ => P)) :=
    ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id)
  exact (ProbabilityMeasure.continuous_integral
    (BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk _
      ((continuous_Z hk j).log fun u => (z_pos hk u).ne')))).comp h

theorem vertex_control (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) (j : ℕ) (P : Law) :
    ‖poissonMass d j * ∫ u, log (Z k (inputs u)) ∂(listLaw P j)‖ ≤
      poissonMass d j * j * (-log (1-1/(k:ℝ))) := by
  have hp : 0 ≤ poissonMass d j := by unfold poissonMass; positivity
  rw [norm_mul,Real.norm_eq_abs (poissonMass d j),abs_of_nonneg hp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp
  have : IsProbabilityMeasure (listLaw P j) := by unfold listLaw; infer_instance
  simpa using (norm_integral_le_of_norm_le_const (μ := listLaw P j)
    (Filter.Eventually.of_forall (fun u => log_bound hk u)))

theorem summable_vertex (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) (P : Law) :
    Summable (fun j => poissonMass d j * ∫ u, log (Z k (inputs u)) ∂(listLaw P j)) :=
  Summable.of_norm_bounded ((mass_mean hd).summable.mul_right _) (fun j => vertex_control hk hd j P)

theorem q_pos (hk : 2 ≤ k) (u v : UnitInterval) : 0 < q k u v := by
  apply lt_of_lt_of_le (base_pos hk)
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_of_le_one_left (sub_nonneg.mpr v.property.2)
    (sub_le_self _ u.property.1)).trans (sub_le_self _ v.property.1)

theorem continuous_edge (hk : 2 ≤ k) :
    Continuous (fun P : Law => ∫ uv, log (q k uv.1 uv.2) ∂(P.toMeasure.prod P.toMeasure)) := by
  have h : Continuous (fun P : Law => P.prod P) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have hq : Continuous (fun z : UnitInterval × UnitInterval => q k z.1 z.2) := by
    unfold q; fun_prop
  exact (ProbabilityMeasure.continuous_integral
    (BoundedContinuousFunction.mkOfCompact (ContinuousMap.mk _
      (hq.log (fun z => (q_pos hk _ _).ne'))))).comp h

theorem continuous_phi (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) :
    Continuous (phi k d) := by
  unfold phi
  exact (continuous_tsum (fun j => continuous_const.mul (continuous_vertex hk j))
    ((mass_mean hd).summable.mul_right _) (vertex_control hk hd)).sub
      (continuous_const.mul (continuous_edge hk))

theorem optimizer_exists (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) :
    ∃ P : Law, ∀ Q : Law, phi k d P ≤ phi k d Q := by
  let z : UnitInterval := ⟨0, le_rfl,zero_le_one⟩
  let P : Law := ⟨Measure.dirac z, by infer_instance⟩
  obtain ⟨R,_,h⟩ := isCompact_univ.exists_isMinOn
    (show (Set.univ : Set Law).Nonempty from ⟨P,Set.mem_univ _⟩) (continuous_phi hk hd).continuousOn
  exact ⟨R,fun Q => h (Set.mem_univ Q)⟩
end Response.ER

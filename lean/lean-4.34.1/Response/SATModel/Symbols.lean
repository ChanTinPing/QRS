module

public import Response.SATModel.ArmNorm
@[expose] public section

/-!
# Moment vectors for marked updates

Form the expectation only after specifying both arms. Swapping the
two arms then gives the sum of the two responses, never two copies of
a preselected sign.
-/
noncomputable section
namespace Response.SATModel.Field.Packet
open MeasureTheory Real Finsupp Finset
open ER (Law UnitInterval)
open SAT (Input independent fullValue mult)
open SATSign (invValue update_inv_formula)
open scoped RealInnerProductSpace

def reported (u : Spot) (v : Input) : UnitInterval :=
  mirror (SAT.report (step u.val v).1 (step u.val v).2)

variable {A : Law}

theorem positive_report (ha : Alive A) (u : Spot) :
    ∀ᵐ v ∂independent A A, 0 < (reported u v).val := by
  unfold independent
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha.1] with v hv
  let z := (step u.val v).2
  exact (update_inv_formula (mul_pos u.property.1 hv) z.property.1 z.property.2).1

theorem report_letter (ha : Alive A) (u : Spot) :
    Integrable (fun v => letter (reported u v)) (independent A A) := by
  have hm : Measurable (reported u) :=
    (show Measurable mirror by unfold mirror; fun_prop).comp
      (SAT.report_meas.comp (step_meas u.val))
  apply letter_int hm (positive_report ha u)
  have hg : Integrable (fun v : Input => 1 +
      (u.val.1.val⁻¹ * invValue v.1 - 1) * (u.val.2.val*v.2.val)) (independent A A) :=
    (integrable_const 1).add (((ha.2.const_mul _).sub (integrable_const 1)).mul_prod
      (SAT.compact_int (continuous_const.mul continuous_subtypeVal)))
  apply hg.congr
  unfold independent
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha.1] with v hv
  let z := (step u.val v).2
  refine Eq.trans ?_ (update_inv_formula (mul_pos u.property.1 hv) z.property.1 z.property.2).2.symm
  rw [mul_inv]
  rfl

def output (A : Law) (u : Spot) : Space :=
  ∫ v, letter (reported u v) ∂independent A A

theorem output_coord (ha : Alive A) (u : Spot) (n : ℕ) :
    coord (output A u) n = read (independent A A) (step u.val) (n+1) := by
  rw [output,coord_int (report_letter ha u),read]
  apply integral_congr_ae
  filter_upwards [positive_report ha u] with p hp
  rw [letter_pos hp,coord_atom]
  simp [reported,mirror]

theorem base_id : step base.val = id := by
  funext v
  ext <;> simp [base,step,mult,fullValue]

theorem wall_left (s : Probe) : step (wall true s).val = left s.val := by
  funext v
  ext <;> simp [wall,left,step,mult,fullValue]

theorem wall_right (s : Probe) : step (wall false s).val = right s.val := by
  funext v
  ext <;> simp [wall,right,step,mult,fullValue]

theorem output_base (ha : Alive A) : output A base = vector (updateLaw A) := by
  apply coord_ext
  intro n
  rw [output_coord ha,base_id,read_update,vector_coord (update_cost ha).1]

theorem output_atom (ha : Alive A) (u : Spot) (p : Probe) :
    ⟪atom p, output A u⟫ = collect A (fun v => obs p.val (step u.val v)) := by
  apply (coord_inner _ _).unique
  apply (obs_series (μ := independent A A) p.property (step_meas u.val)).congr_fun
  intro n
  rw [output_coord ha,coord_atom]

theorem output_view (ha : Alive A) (u : Spot) (x : Sample) :
    ⟪Bridge.combine atom x, output A u⟫ = collect A (fun v => view x (step u.val v)) := by
  simp only [Bridge.combine,linearCombination_apply,Finsupp.sum,sum_inner,real_inner_smul_left,
    output_atom ha,collect,view]
  rw [integral_finsetSum x.support (fun p _ => (obs_int p.property (step_meas u.val)).const_mul (x p))]
  simp only [integral_const_mul]

#print axioms output_view
end Response.SATModel.Field.Packet

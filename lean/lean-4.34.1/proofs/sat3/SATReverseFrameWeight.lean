module

public import SATReverseOracleMark
public import SATReverseTiltedScoring
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ}

def wave (G : Surface d→ℝ) (p : Arena) :=
  pairBlend (p.1.1 0) (p.1.2 0) (fun i j=>G ((frame d p).1,p.2,i,j))

theorem wave_meas (G : Surface d→ℝ) : Measurable (wave G) := by
  have h (i j : Bool) : Measurable (fun p : Arena=>G ((frame d p).1,p.2,i,j)) :=
    (measurable_of_countable (fun z : Shape d × Bool × Bool=>G (z.1,z.2,i,j))).comp (frame_meas d)
  have x : Measurable (fun p : Arena=>(p.1.1 0).val) :=
    ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_fst)).subtypeVal
  have y : Measurable (fun p : Arena=>(p.1.2 0).val) :=
    ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_fst)).subtypeVal
  unfold wave pairBlend blend
  exact (x.mul ((y.mul (h true true)).add ((measurable_const.sub y).mul (h true false)))).add
    ((measurable_const.sub x).mul ((y.mul (h false true)).add ((measurable_const.sub y).mul (h false false))))

theorem wave_eq {G : Surface d→ℝ} {C : ℝ} (hg : ∀ z,|G z|≤C) :
    (∫ z,G (plate d z.1 z.2) ∂clauseCavityRecordLaw.prod signPair) = ∫ p,wave G p ∂fields := by
  have h := (measurable_of_countable G).comp (plate_meas d)
  have hi : Integrable (fun z=>G (plate d z.1 z.2)) (clauseCavityRecordLaw.prod signPair) :=
    Integrable.of_bound h.aestronglyMeasurable C (.of_forall fun z=>by rw [Real.norm_eq_abs]; exact hg _)
  have hj : Integrable (wave G) fields := Integrable.of_bound (wave_meas G).aestronglyMeasurable C
    (.of_forall fun z=>by rw [Real.norm_eq_abs];unfold wave pairBlend; apply blend_abs; intro i; apply blend_abs; intro j; exact hg _)
  erw [integral_prod_symm _ hi,integral_prod_symm _ hj]
  refine integral_congr_ae (.of_forall fun z=>?_)
  have ht : Integrable (fun c=>G (plate d c z)) clauseCavityRecordLaw :=
    Integrable.of_bound (h.comp measurable_prodMk_right).aestronglyMeasurable C
      (.of_forall fun _=>by rw [Real.norm_eq_abs]; exact hg _)
  rw [clauseCavityRecordLaw] at ht ⊢
  dsimp only
  rw [Measure.integral_compProd ht]
  apply integral_congr_ae
  filter_upwards [validMarkedPair] with t ht'
  rw [Kernel.parallelComp_apply]
  exact mark_bill t ht'.1 ht'.2 (f:=fun i j=>G ((actualShapeReport d t.1,actualShapeReport d t.2),z,i,j))
    (fun _ _=>hg _)

def residualBill (d : ℕ) := ∫ p, |residual d p-1| ∂clauseCavityRecordLaw

theorem weighted_wave (i : Fin 3) {G : Surface d→ℝ} {C : ℝ} (hg : ∀ z,|G z| ≤ C) :
    |(∫ w,keepTilt d (ink d w i) * G (face i (ink d w)) ∂actualClauseSignedWordBase) -
      ∫ p,wave G p ∂fields| ≤ C*residualBill d := by
  rw [tilt_real,←wave_eq hg]
  let μ := clauseCavityRecordLaw.prod signPair
  have hp : MeasurePreserving Prod.fst μ clauseCavityRecordLaw :=
    measurePreserving_fst (μ:=clauseCavityRecordLaw) (ν:=signPair)
  have hr := (residual_meas d).comp hp.measurable
  have h := (measurable_of_countable G).comp (plate_meas d)
  have hi : Integrable (fun z=>G (plate d z.1 z.2)) μ :=
    Integrable.of_bound h.aestronglyMeasurable C (.of_forall fun z=>by rw [Real.norm_eq_abs]; exact hg _)
  have hj : Integrable (fun z=>residual d z.1 * G (plate d z.1 z.2)) μ :=
    hi.bdd_mul (c:=baseMiss⁻¹) hr.aestronglyMeasurable (.of_forall fun z=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (residual_range d z.1).1];exact (residual_range d z.1).2)
  have ht := continuous_abs.measurable.comp ((residual_meas d).sub (measurable_const (a:=(1:ℝ))))
  have hu : Integrable (fun z=>|residual d z.1-1|) μ :=
    Integrable.of_bound (ht.comp hp.measurable).aestronglyMeasurable (baseMiss⁻¹+1)
      (.of_forall fun z=>by
        rw [Real.norm_eq_abs,abs_abs]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (residual_range d z.1).1,abs_one]
        exact add_le_add (residual_range d z.1).2 le_rfl)
  have hm : (∫ z,|residual d z.1-1| ∂μ) = residualBill d := by
    erw [←integral_map hp.measurable.aemeasurable ht.aestronglyMeasurable,hp.map_eq];rfl
  rw [←integral_sub hj hi,←Real.norm_eq_abs,←hm,←integral_const_mul]
  refine norm_integral_le_of_norm_le (hu.const_mul C) (.of_forall fun z=>?_)
  rw [Real.norm_eq_abs,←sub_one_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _)

#print axioms wave_eq
#print axioms weighted_wave
end Response.SATModel.ReverseReport.Cavity

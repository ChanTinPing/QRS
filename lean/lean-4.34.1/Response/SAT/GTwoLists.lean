module

public import Response.SAT.GArmSplit
public import Response.SAT.GShuffle
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
variable {ρ : Law} {ν M : ChannelLaw} {d : ℝ} {P : Scalar}

def portion (i : Bool) (x : Input) := if i then excess x else x.2.val
def lists (i : Bool) (T : Scalar) := if i then T else Measure.dirac fullValue

instance (i : Bool) (T : Scalar) [IsFiniteMeasure T] : IsFiniteMeasure (lists i T) := by
  unfold lists; split <;> infer_instance

theorem portion_cont (i : Bool) : Continuous (portion i) := by
  unfold portion excess; split <;> fun_prop

theorem portion_mem (i : Bool) (x : Input) : portion i x ∈ Set.Icc (0:ℝ) 1 := by
  cases i
  · exact x.2.property
  exact ⟨root_gap _,(sub_le_self _ x.2.property.1).trans (sqrt_le_one.mpr x.2.property.2)⟩

theorem tail_fin (hr : Regular ρ) (hn : Calibrated ρ ν) (d : ℝ) :
    IsFiniteMeasure (tailLaw d ν) := by
  have hs : SafeArm (Reflection.hit ν ν) := (hn.push hn avoid_cont avoid_affine).safe hr.avoid_safe
  have := bits_fin hs
  unfold tailLaw; infer_instance

theorem base_foot (ρ : Law) (P : Scalar) [IsFiniteMeasure P] :
    footprint (ρ.toMeasure.prod P) baseline (Function.uncurry mult) =
    conv (paidPrior ρ) (paidRoot P) := by
  simp only [footprint,conv,paidPrior,paidRoot,byWeight,baseline]
  rw [prod_withDensity measurable_subtypeVal.ennreal_ofReal
    (show Measurable (fun x : UnitInterval => √x.val) by fun_prop).ennreal_ofReal]
  simp only [ENNReal.ofReal_mul (Set.mem_Icc.mp (Subtype.property _)).1]

theorem portion_foot (hd : 0 ≤ d) (hr : Regular ρ) (hn : Calibrated ρ ν) (i : Bool) :
    footprint (armPair d ν).toMeasure (portion i) Prod.fst =
    footprint ((armPrior d ρ).toMeasure.prod (lists i (tailLaw d ν)))
      baseline (Function.uncurry mult) := by
  have := tail_fin hr hn d
  rw [base_foot]
  cases i
  · have : IsFiniteMeasure (byWeight (armPair d ν).toMeasure (portion false)) :=
      isFiniteMeasure_withDensity_ofReal (compact_int (portion_cont false)).2
    unfold footprint
    apply scalar_ext
    intro n
    rw [integral_map measurable_fst.aemeasurable (pow_char n).cont.aestronglyMeasurable,
      weighted _ (portion_cont _).measurable (fun x => (portion_mem _ x).1),
      (pow_char n).product, paid_prior (hn.arm d), paid_root]
    simp [lists,rad,fullValue,mixed,mono,portion,powAt]
  exact split_arm hd hr hn

def PieceBound (f : Input → ℝ) : Prop :=
  Measurable f ∧ ∀ z : Input, 0 < z.1.val → 0 < z.2.val →
    ‖f z‖ ≤ 3 * reciprocal z.2

theorem portion_int {f : Input → ℝ} (hf : PieceBound f) (hs : SafeArm M) (i j : Bool) :
    Integrable (armCharge (portion i) (portion j) f Prod.fst) (coupled M M) := by
  have hm : Measurable (armCharge (portion i) (portion j) f Prod.fst) :=
    (((portion_cont i).measurable.comp measurable_fst).mul
      ((portion_cont j).measurable.comp measurable_snd)).mul
        (hf.1.comp ((measurable_fst.comp measurable_fst).prodMk
           (measurable_fst.comp measurable_snd)))
  unfold coupled
  apply ((hs.2.comp_snd M.toMeasure).const_mul 3).mono' hm.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs.1,
    Measure.quasiMeasurePreserving_snd.ae hs.1] with z hz hz'
  have hu := portion_mem i z.1
  have hv := portion_mem j z.2
  rw [armCharge,norm_mul,Real.norm_of_nonneg (mul_nonneg hu.1 hv.1)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_right hu.1 hv.2).trans hu.2)).trans (hf.2 _ hz hz')

def SplitBill (f : Bool → Input → ℝ) (z : Input × Input) :=
  armCharge (portion false) (portion false) (f false) Prod.fst z +
  (armCharge (portion true) (portion false) (f false) Prod.fst z +
    armCharge (portion false) (portion true) (f true) Prod.fst z +
    armCharge (portion true) (portion true) (f true) Prod.fst z)

theorem split_price (hd : 0 ≤ d) (hr : Regular ρ) (hn : Calibrated ρ ν)
    {f : Bool → Input → ℝ} (hf : ∀ i, PieceBound (f i))
    {H : Input × Input → ℝ}
    (hh : ∀ z : Input × Input, 0 < z.1.1.val → 0 < z.2.1.val →
      0 ≤ H z ∧ H z ≤ SplitBill f z)
    {x y : ℝ}
    (hx : ∀ r : UnitInterval, 0 < r.val →
        panelCost (armPrior d ρ).toMeasure (f false) (r,fullValue) +
        panelCost (armPrior d ρ).toMeasure (f true) (fullValue,r) ≤ x)
    (hy : ∀ z : Input, 0 < z.1.val → 0 < z.2.val →
        panelCost (armPrior d ρ).toMeasure (f true) z ≤ y) :
    (∫ z, H z ∂coupled (armPair d ν) (armPair d ν)) ≤
      panelCost (armPrior d ρ).toMeasure (f false) (fullValue,fullValue) +
      ((exp (kappa d ν / 2)-1)*x + (exp (kappa d ν / 2)-1)^2*y) := by
  have := tail_fin hr hn d
  obtain ⟨ht,hm⟩ := tail_total hd hr hn
  have hs := (hn.arm d).safe (hr.safe_arm d)
  have hi (i j : Bool) := portion_int (hf j) hs i j
  have he (i j : Bool) := group_charge (armPair d ν) (armPrior d ρ).toMeasure
    (lists i (tailLaw d ν)) (lists j (tailLaw d ν))
    (portion_cont i) (portion_cont j) (fun x => (portion_mem i x).1)
    (fun x => (portion_mem j x).1) (portion_foot hd hr hn i) (portion_foot hd hr hn j)
    (hf j).1 (hi i j)
  have hc : ∀ᵐ z ∂coupled (armPair d ν) (armPair d ν),
      0 ≤ H z ∧ H z ≤ SplitBill f z := by
    unfold coupled
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs.1,
      Measure.quasiMeasurePreserving_snd.ae hs.1] with z h₁ h₂
    exact hh z h₁ h₂
  have ha := (hi true false).add (hi false true)
  have hb := ha.add (hi true true)
  refine le_trans (integral_mono_of_nonneg (hc.mono (fun _ h => h.1))
    ((hi false false).add hb) (hc.mono (fun _ h => h.2))) ?_
  rw [integral_add' (hi false false) hb,integral_add' ha (hi true true),
    integral_add' (hi true false) (hi false true),
    (he false false).2,(he true false).2,(he false true).2,(he true true).2,← hm]
  apply add_le_add
  · rw [integral_prod _ (he false false).1]
    simp only [lists,Bool.false_eq_true,ite_false,integral_dirac,le_refl]
  exact shared_extra fullValue ht (he true false).1 (he false true).1
    (he true true).1 hx hy

end Response.SAT.Frame
#print axioms Response.SAT.Frame.split_price

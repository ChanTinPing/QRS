module

public import Response.SAT.GScalarZ
public import Response.SAT.GBox
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open SATModel.Field (Alive spectrum Box Rates arm_warning read_update update_warning)
open SATModel.Field.Mesh (surrogate verified_accurate uniform_arm anchors)
variable {P : Law} {r D d : ℝ}

def spike (r : ℝ) (n : ℕ) (s : UnitInterval) :=
  √r * s.val * (1-r*s.val)^n
def sig (P : Law) (r : ℝ) (n : ℕ) := ∫ s, spike r n s ∂P.toMeasure

theorem spike_nonneg (hr : r ∈ Set.Ioc (0:ℝ) 1) (n : ℕ) (s : UnitInterval) :
    0 ≤ spike r n s := mul_nonneg (mul_nonneg (sqrt_nonneg _) s.property.1)
      (pow_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right hr.1.le s.property.2).trans hr.2)) n)

theorem Z_series (hp : Alive P) (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1) :
    HasSum (fun n => sig P r n*sig P D n) (Z P r D) := by
  let F := fun (n : ℕ) (z : Input) => spike r n z.1 * spike D n z.2
  have hs : ∀ᵐ z ∂independent P P, HasSum (fun n => F n z) (atomZ r D z.1.val z.2.val) := by
    have hl : ∀ᵐ p ∂independent P P, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hp.1
    have hu : ∀ᵐ p ∂independent P P, 0 < p.2.val := Measure.quasiMeasurePreserving_snd.ae hp.1
    filter_upwards [hl,hu] with z ha hb
    have ha' := mul_pos hr.1 ha
    have hb' := mul_pos hD.1 hb
    have hv := sub_nonneg.mpr ((mul_le_of_le_one_right hr.1.le z.1.property.2).trans hr.2)
    have hw := sub_nonneg.mpr ((mul_le_of_le_one_right hD.1.le z.2.property.2).trans hD.2)
    have hf := hasSum_geometric_of_lt_one (mul_nonneg hv hw)
      ((mul_le_of_le_one_right hv (sub_le_self _ hb'.le)).trans_lt (sub_lt_self _ ha'))
    have he := hf.mul_left (√(r*D)*z.1.val*z.2.val)
    rw [show 1-(1-r*z.1.val)*(1-D*z.2.val) = r*z.1.val+D*z.2.val-r*D*z.1.val*z.2.val
      by ring, ←div_eq_mul_inv] at he
    refine he.congr_fun fun n => ?_
    unfold F spike
    rw [mul_pow,sqrt_mul hr.1.le]
    ring
  have hh : HasSum (fun n => ∫ z, F n z ∂independent P P) (Z P r D) := by
    apply hasSum_integral_of_dominated_convergence F
    · exact fun n => (show Continuous (F n) by unfold F spike; fun_prop).aestronglyMeasurable
    · intro n
      filter_upwards with z
      exact (Real.norm_of_nonneg (mul_nonneg (spike_nonneg hr n z.1)
        (spike_nonneg hD n z.2))).le
    · exact hs.mono fun _ h => h.summable
    · exact (Z_int hr hD hp hp).congr (hs.mono fun _ h => h.tsum_eq.symm)
    exact hs
  exact hh.congr_fun fun n => (integral_prod_mul (μ:=P.toMeasure) (ν:=P.toMeasure)
    (spike r n) (spike D n)).symm

theorem Z_cross (hp : Alive P) (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1) :
    Z P r D + Z P r D ≤ Z P r r + Z P D D := by
  have h := Z_series hp hr hD
  apply hasSum_le _ (h.add h) ((Z_series hp hr hr).add (Z_series hp hD hD))
  intro n
  linarith only [sq_nonneg (sig P r n - sig P D n)]

theorem Z_diag (hp : Alive P) (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    Z P r r ≤ Z P 1 1 := by
  have h : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  refine integral_mono_ae (Z_int hr hr hp hp) (Z_int h h hp hp) ?_
  have hl : ∀ᵐ p ∂independent P P, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hp.1
  have hu : ∀ᵐ p ∂independent P P, 0 < p.2.val := Measure.quasiMeasurePreserving_snd.ae hp.1
  filter_upwards [hl,hu] with z ha hb
  rw [atomZ,atomZ,←sq,sqrt_sq hr.1.le,one_mul,sqrt_one,one_mul,one_mul,sq,
    show r*z.1.val + r*z.2.val-r*r*z.1.val*z.2.val =
         r*(z.1.val+z.2.val-r*z.1.val*z.2.val) by ring, mul_assoc r,
    mul_div_mul_left _ _ hr.1.ne']
  have h0 : 0 < z.1.val+z.2.val-z.1.val*z.2.val := by
    linarith only [mul_le_of_le_one_right ha.le z.2.property.2,hb]
  refine div_le_div_of_nonneg_left (mul_pos ha hb).le h0 ?_
  linarith only [mul_le_of_le_one_left (mul_pos ha hb).le hr.2]

theorem Z_mass (hp : Alive P) : Z P 1 1 = 1-2*SATModel.moment (SATModel.Field.updateLaw P) 1 := by
  let u := fun z : Input => (report z.1 z.2).val
  have hi : Integrable u (independent P P) := by
    refine (integrable_const (μ:=independent P P) (1:ℝ)).mono' ?_ ?_
    · exact (measurable_subtypeVal.comp report_meas).aestronglyMeasurable
    filter_upwards with z
    exact (norm_of_nonneg (report z.1 z.2).property.1).le.trans (report z.1 z.2).property.2
  have hj : Integrable (fun z => u z.swap) (independent P P) := by
    refine (integrable_const (μ:=independent P P) (1:ℝ)).mono' ?_ ?_
    · exact ((measurable_subtypeVal.comp report_meas).comp measurable_swap).aestronglyMeasurable
    filter_upwards with z
    exact (norm_of_nonneg (report z.2 z.1).property.1).le.trans (report z.2 z.1).property.2
  rw [←read_update]
  simp only [SATModel.Field.read,id_eq,pow_one]
  change Z P 1 1 = 1-2*(∫ z, u z ∂independent P P)
  have he : (∫ z, u z.swap ∂independent P P) = ∫ z, u z ∂independent P P :=
    integral_prod_swap u
  have h1 : (∫ _z, (1:ℝ) ∂independent P P) = 1 := by simp
  rw [two_mul]
  conv_rhs =>
    arg 2
    arg 2
    rw [←he]
  have hi' : Integrable (fun z => u z + u z.swap) (independent P P) := hi.add hj
  conv_rhs => rw [←integral_add hi hj,← h1,←integral_sub (integrable_const _) hi']
  have hl : ∀ᵐ p ∂independent P P, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hp.1
  refine integral_congr_ae ?_
  filter_upwards [hl] with z ha
  have h0 : 0 < z.1.val+z.2.val-z.1.val*z.2.val := by
    linarith only [mul_le_of_le_one_left z.2.property.1 z.1.property.2,ha]
  simp only [atomZ,one_mul,sqrt_one,u,report,update,force,W,Prod.fst_swap,Prod.snd_swap]
  rw [show z.2.val+z.1.val-z.2.val*z.1.val = z.1.val+z.2.val-z.1.val*z.2.val by ring,
    ←add_div,sub_div' h0.ne']
  congr 1
  ring

theorem Z_le (hd : d ∈ Rates) (hp : P ∈ Box) (he : SAT.scalar d P = P)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1) :
    Z (armPrior d P) r D ≤ 0.142 := by
  obtain ⟨ha,_,_⟩ := uniform_arm verified_accurate hd hp
  rw [arm_warning] at ha
  have hu := update_warning d P
  rw [arm_warning,he] at hu
  have h₁ : ((4291990799:ℕ):ℝ) ≤ 10^10*SATModel.moment P 1 := (anchors hp 0).1
  norm_num at h₁
  have hx := Z_mass ha
  rw [hu] at hx
  linarith only [Z_cross ha hr hD,Z_diag ha hr,Z_diag ha hD,hx,h₁]

theorem Z_swap (P : Law) (r D : ℝ) : Z P r D = Z P D r := by
  rw [Z,Z,independent,←integral_prod_swap (μ:=P.toMeasure) (ν:=P.toMeasure)
    (fun z : Input => atomZ D r z.1.val z.2.val)]
  apply integral_congr_ae
  filter_upwards with z
  exact atom_swap _ _ _ _

theorem Z_tail (hp : Alive P) (hm : SATModel.moment P 1 ≤ 0.31)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1) :
    Z P r D ≤ 0.31 * (√D/√r) := by
  have hi : Integrable (fun z : UnitInterval => z.val) P.toMeasure := by
    refine (integrable_const (μ:=P.toMeasure) (1:ℝ)).mono'
      measurable_subtypeVal.aestronglyMeasurable ?_
    filter_upwards with z
    exact (norm_of_nonneg z.property.1).le.trans z.property.2
  let f := fun z : UnitInterval => z.val * (√D/√r)
  have hj : Integrable (fun z : Input => f z.2) (independent P P) :=
    (hi.mul_const _).comp_snd P.toMeasure
  have hlim : (∫ z : Input, f z.2 ∂independent P P) =
      SATModel.moment P 1 * (√D/√r) := by
    rw [independent, integral_prod _ hj]
    simp [f,SATModel.moment,integral_mul_const]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (div_nonneg (sqrt_nonneg D) (sqrt_nonneg r)))
  rw [←hlim]
  refine integral_mono_ae (Z_int hr hD hp hp) hj ?_
  have hl : ∀ᵐ p ∂independent P P, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hp.1
  filter_upwards [hl] with z ha
  have h := mul_pos hr.1 ha
  have hb := z.2.property.1
  rw [atomZ,sqrt_mul hr.1.le]
  refine le_trans (div_le_div_of_nonneg_left (by positivity) h
    (den_left hr z.1.property hD z.2.property)) ?_
  dsimp only [f]
  have hs := sqrt_pos.mpr hr.1
  rw [div_le_iff₀ h]
  apply le_of_eq
  field_simp
  rw [sq_sqrt hr.1.le]
  ring
 
end Response.SAT.Frame
#print axioms Response.SAT.Frame.Z_le
#print axioms Response.SAT.Frame.Z_tail

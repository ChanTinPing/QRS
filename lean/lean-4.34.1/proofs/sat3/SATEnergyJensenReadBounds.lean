module

public import SATEnergyJensenMomentRows
public import SATEnergyOrdinaryMomentBudget
@[expose] public section

/-! The first 27 actual integrated coefficient rows are bounded by the
finite rational certificate. The entire positive tail uses the single
true inverse-moment budget and monotonicity, not an extrapolated row. -/
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Finset Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge
open Response.SATModel (moment_mem)
open Response.SATModel.Field (moment_down)

abbrev witnessQ : ℝ := 6332/10000

theorem warp_unit {q V : ℝ} (hq : 0<q) (hV : V∈Set.Icc 0 1) : warp q V ∈ Set.Icc 0 1 := by
  have hd := warpDenom_pos hq hV.1 hV.2
  unfold warp
  refine ⟨div_nonneg hV.1 hd.le,(div_le_one hd).mpr ?_⟩
  unfold warpDenom
  nlinarith only [mul_nonneg hq.le (sub_nonneg.mpr hV.2)]

theorem cumulativeCompl_range (j : ℕ) {z : ℝ} (hz : z∈Set.Icc 0 1) :
    cumulativeCompl j z∈Set.Icc 0 1 := by
  have hz0 := hz.1
  have hz1 := sub_nonneg.mpr hz.2
  refine ⟨?_,?_⟩
  · unfold cumulativeCompl
    positivity
  · rw [← sub_nonneg,cube_prefix_identity]
    exact mul_nonneg (pow_nonneg hz1 _) (sum_nonneg (fun i _ =>
      mul_nonneg (by positivity) (pow_nonneg hz0 _)))

def witnessReadCoeff (j : ℕ) (z : UnitInterval) : ℝ :=
  ordinaryCumulative j z.val+(308/1000:ℝ)*(1-cumulativeCompl j (warp witnessQ z.val))

def witnessCoeff (ρ : Law) (j : ℕ) : ℝ :=
  moment ρ (j+2)*(∫ z,witnessReadCoeff j z ∂ρ.toMeasure)

theorem witnessCoeff_bounds (j : ℕ) (z : UnitInterval) :
    witnessReadCoeff j z ∈ Set.Icc 0 (2*((j:ℝ)+1)) := by
  have hz := z.property
  have hc := cumulativeCompl_range j (warp_unit (by norm_num : (0:ℝ)<witnessQ) z.property)
  have ho := ordinaryCumulative_nonneg j hz
  have hu : ordinaryCumulative j z.val≤((j:ℝ)+1) := by
    rw [ordinaryCumulative_closed]
    apply (sub_le_self _ (mul_nonneg (by positivity) (pow_nonneg hz.1 _))).trans
    calc
      _ ≤ ∑ i∈range (j+1), (1:ℝ) := sum_le_sum (fun i _ => pow_le_one₀ hz.1 hz.2)
      _ = _ := by simp
  unfold witnessReadCoeff
  constructor
  · exact add_nonneg ho (mul_nonneg (by norm_num) (sub_nonneg.mpr hc.2))
  · have hc0 : 0≤cumulativeCompl j (warp witnessQ z.val) := hc.1
    have hj : (0:ℝ)≤j := Nat.cast_nonneg j
    have hcc : (308/1000:ℝ)*(1-cumulativeCompl j (warp witnessQ z.val))≤1 := by
      have he := mul_le_mul_of_nonneg_left (sub_le_self (1:ℝ) hc0) (by norm_num : (0:ℝ)≤308/1000)
      linarith only [he]
    exact (add_le_add hu (hcc.trans (by linarith only [hj] : (1:ℝ)≤(j:ℝ)+1))).trans_eq (by ring)

theorem witnessReadCoeff_continuous (j : ℕ) : Continuous (witnessReadCoeff j) := by
  have hU : Continuous (fun z : UnitInterval => ordinaryCumulative j z.val) := by
    unfold ordinaryCumulative
    fun_prop
  have hs : Continuous (fun z : UnitInterval => warpDenom witnessQ z.val) := by unfold warpDenom; fun_prop
  have hw : Continuous (fun z : UnitInterval => warp witnessQ z.val) :=
    continuous_subtypeVal.div hs (fun z : UnitInterval =>
      (warpDenom_pos (by norm_num : (0:ℝ)<witnessQ) z.property.1 z.property.2).ne')
  have hc : Continuous (cumulativeCompl j) := by unfold cumulativeCompl; fun_prop
  exact hU.add (continuous_const.mul (continuous_const.sub (hc.comp hw)))

theorem witness_integral_split (ρ : Law) (j : ℕ) :
    (∫ z,witnessReadCoeff j z ∂ρ.toMeasure) =
      (∑ i∈range (j+1),moment ρ (i+1))-((j:ℝ)+1)*moment ρ (j+2) +
        (308/1000:ℝ)*(1-∫ z : UnitInterval,cumulativeCompl j (warp witnessQ z.val) ∂ρ.toMeasure) := by
  have h1 : Continuous (fun z : UnitInterval => ordinaryCumulative j z.val) := by
    unfold ordinaryCumulative
    fun_prop
  have hs : Continuous (fun z : UnitInterval => warpDenom witnessQ z.val) :=
    by unfold warpDenom; fun_prop
  have hw : Continuous (fun z : UnitInterval => warp witnessQ z.val) :=
    continuous_subtypeVal.div hs (fun z : UnitInterval =>
      (warpDenom_pos (by norm_num : (0:ℝ)<witnessQ) z.property.1 z.property.2).ne')
  have hC : Continuous (fun z : UnitInterval => cumulativeCompl j (warp witnessQ z.val)) := by
    unfold cumulativeCompl
    fun_prop
  unfold witnessReadCoeff
  let d := fun z : UnitInterval => cumulativeCompl j (warp witnessQ z.val)
  have hd : Integrable d ρ.toMeasure := Response.SAT.compact_int hC
  change (∫ z : UnitInterval,ordinaryCumulative j z.val+(308/1000:ℝ)*(1-d z) ∂ρ.toMeasure)=_
  have hD : Integrable (fun z : UnitInterval => (308/1000:ℝ)*(1-d z)) ρ.toMeasure :=
    ((integrable_const (1:ℝ)).sub hd).const_mul _
  rw [integral_add (Response.SAT.compact_int h1) hD,integral_const_mul,
    integral_sub (integrable_const (1:ℝ)) hd,ordinaryCumulative_integral]
  simp [d]

theorem jensenCoeffR_cast (j k r : ℕ) :
    (jensenCoeffR j k r:ℝ)=jensenMono witnessQ j k r := by
  unfold jensenCoeffR jensenMono cumulativeCoeff witnessQ
  push_cast
  rfl

theorem jensen_lower_le_true (ρ : Law) (hp : ρ∈Response.SATModel.Field.Box) (j : ℕ) (hj : j<27) :
    (jensenLowerR j:ℝ) ≤ ∫ z : UnitInterval,cumulativeCompl j (warp witnessQ z.val) ∂ρ.toMeasure := by
  refine le_trans ?_ (jensenLowerPoly_read ρ witnessQ 7 j (by norm_num) (by norm_num))
  unfold jensenLowerR
  push_cast
  apply sum_le_sum
  intro k hk
  apply sum_le_sum
  intro r hr
  have hm := jensenMomentBounds ρ hp (j+r+1) (by omega) (by
    have hk' := mem_range.mp hk
    have hr' := mem_range.mp hr
    omega)
  rw [jensenCoeffR_cast]
  by_cases h : r%2=0
  · have he : (-1:ℝ)^r=1 := by
      have e : Even r := Nat.even_iff.mpr h
      exact e.neg_one_pow
    have hp : 0≤jensenMono witnessQ j k r := by
      unfold jensenMono cumulativeCoeff
      rw [he]
      norm_num [witnessQ]; positivity
    simpa only [jensenBoundR,ite_eq_left h] using mul_le_mul_of_nonneg_left hm.1 hp
  · have he : (-1:ℝ)^r= -1 := by
      have e : Odd r := Nat.odd_iff.mpr (by omega)
      exact e.neg_one_pow
    have hp : jensenMono witnessQ j k r≤0 := by
      unfold jensenMono cumulativeCoeff
      rw [he]
      have hq : 0≤1-witnessQ := by norm_num
      apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (by positivity) (by norm_num)) (by positivity)
      · positivity
    simpa only [jensenBoundR,ite_eq_right h] using mul_le_mul_of_nonpos_left hm.2 hp

theorem witnessCoeff_finite_bound (ρ : Law) (hp : ρ∈Response.SATModel.Field.Box) (j : ℕ) (hj : j<27) :
    witnessCoeff ρ j ≤ (jensenRowR j:ℝ) := by
  have hL := jensen_lower_le_true ρ hp j hj
  have h0 : 0≤ ∫ z : UnitInterval,cumulativeCompl j (warp witnessQ z.val) ∂ρ.toMeasure :=
    integral_nonneg (fun z => (cumulativeCompl_range j (warp_unit (by norm_num : (0:ℝ)<witnessQ) z.property)).1)
  have hOrd :
      (∑ i∈range (j+1),moment ρ (i+1))-((j:ℝ)+1)*moment ρ (j+2) ≤ (jensenOrdR j:ℝ) := by
    unfold jensenOrdR
    push_cast
    have hs : (∑ i∈range (j+1),moment ρ (i+1))≤∑ i∈range (j+1),(jensenHiR (i+1):ℝ) :=
      sum_le_sum (fun i hi => (jensenMomentBounds ρ hp _ (by omega) (by have h:=mem_range.mp hi; omega)).2)
    exact sub_le_sub hs (mul_le_mul_of_nonneg_left
      (jensenMomentBounds ρ hp _ (by omega) (by omega)).1 (by positivity))
  have hSum : (∫ z,witnessReadCoeff j z ∂ρ.toMeasure) ≤
      (jensenOrdR j:ℝ)+(308/1000:ℝ)*(1-max 0 (jensenLowerR j:ℝ)) := by
    rw [witness_integral_split]
    apply add_le_add hOrd
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (max_le h0 hL) _) (by norm_num)
  have hPos : 0≤∫ z,witnessReadCoeff j z ∂ρ.toMeasure :=
    integral_nonneg (fun z => (witnessCoeff_bounds j z).1)
  have hm := (jensenMomentBounds ρ hp (j+2) (by omega) (by omega)).2
  have hB : 0≤(jensenOrdR j:ℝ)+(308/1000:ℝ)*(1-max 0 (jensenLowerR j:ℝ)) := hPos.trans hSum
  calc
    _ ≤ (jensenHiR (j+2):ℝ)*((jensenOrdR j:ℝ)+(308/1000:ℝ)*(1-max 0 (jensenLowerR j:ℝ))) :=
      mul_le_mul hm hSum hPos ((moment_mem _ _).1.trans hm)
    _ = (jensenRowDemand j:ℝ) := by unfold jensenRowDemand; push_cast; ring
    _ ≤ _ := by exact_mod_cast jensenRowsChecked ⟨j,hj⟩

theorem witnessCoeff_tail_bound (ρ : Law) (hp : ρ∈Response.SATModel.Field.Box)
    (hBudget : Regular ρ ∧ Response.SATModel.invMoment ρ≤5)
    (j : ℕ) (hj : 27≤j) :
    witnessCoeff ρ j ≤ 183674915469/2500000000000 := by
  have hP : 0≤∫ z,witnessReadCoeff j z ∂ρ.toMeasure :=
    integral_nonneg (fun z => (witnessCoeff_bounds j z).1)
  have hC : 0≤∫ z : UnitInterval,cumulativeCompl j (warp witnessQ z.val) ∂ρ.toMeasure :=
    integral_nonneg (fun z => (cumulativeCompl_range j (warp_unit (by norm_num : (0:ℝ)<witnessQ) z.property)).1)
  have hA : (∫ z,witnessReadCoeff j z ∂ρ.toMeasure) ≤ 4+(308/1000:ℝ) := by
    rw [witness_integral_split]
    have hm := physical_moment_partialSum ρ j hBudget
    have hh := mul_nonneg (by positivity : (0:ℝ)≤((j:ℝ)+1)) (moment_mem ρ (j+2)).1
    have hhC := mul_le_mul_of_nonneg_left (sub_le_self (1:ℝ) hC) (by norm_num : (0:ℝ)≤308/1000)
    linarith only [hm,hh,hhC]
  have hM := (moment_down ρ (show 29≤j+2 by omega)).trans
    (jensenMomentBounds ρ hp 29 (by omega) (by omega)).2
  have hM' : (jensenHiR 29:ℝ)=170543097/10000000000 := by norm_num [jensenHiR,jensenOrbitRow,Response.SATSign.orbitRows]
  unfold witnessCoeff
  rw [hM'] at hM
  refine (mul_le_mul hM hA hP (by norm_num)).trans ?_
  norm_num

#print axioms jensen_lower_le_true
#print axioms witnessCoeff_finite_bound
#print axioms witnessCoeff_tail_bound
end Response.SATModel.EnergyBridge
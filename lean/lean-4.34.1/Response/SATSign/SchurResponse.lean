module

public import Response.SATSign.SchurRows
@[expose] public section

namespace Response.SATSign.Schur
open Finset MeasureTheory Response.ER

def tailUpper (k : ℕ) : ℚ := GAt 0 + ∑ a ∈ range 10,
  (GAt (a+1)-GAt a) * (bern (a+1) (fun j => if j < k+1 then 1 else 0) 0).1

theorem transverseRow_le {α : ℝ} (ρ : Law) (hρ : InOrbitLimits ρ)
    (hreg : Response.SAT.Regular ρ) (hα : 0≤α)
    (hL : (alphaNumerators.lo:ℝ)/(alphaScale:ℝ) ≤ α)
    (hU : α ≤ (alphaNumerators.hi:ℝ)/(alphaScale:ℝ))
    (n k : ℕ) (hkn : k≤n) :
    transverseRow (Response.SAT.armPrior (3*α/2) ρ) n ≤ (tailUpper k:ℝ) := by
  let ν := Response.SAT.armPrior (3*α/2) ρ
  let G' := fun a => (GAt a:ℝ)
  let f := fun a (p : UnitInterval) => (G' (a+1)-G' a)*waitTail p.val k (a+1)
  have hν : ∀ᵐ p ∂ν.toMeasure, 0 < p.val := positive_arm hreg _
  have hfg (a : ℕ) : Integrable (f a) ν.toMeasure := by
    exact Response.SAT.compact_int (((binTest_continuous (a+1)
      (fun j => if j≤k then 1 else 0)).comp continuous_subtypeVal).const_mul _)
  have hF : Integrable (fun p => G' 0 + ∑ a ∈ range 10,f a p) ν.toMeasure :=
    (integrable_const _).add (integrable_finsetSum (f := f) (range 10) (fun a _ => hfg a))
  have hCap : transverseRow ν n ≤ ∫ p,G' 0 + ∑ a ∈ range 10,f a p ∂ν.toMeasure := by
    apply integral_mono_ae (transverseRow_integrable ν hν n) hF
    filter_upwards [hν] with p hp
    refine (waitRow_cap hp p.property.2 n 10 (armRow_antitone ν) (armRow_nonneg ν)
      (fun a ha => armRow_le_G ρ hρ hα hL hU ha)).trans ?_
    apply add_le_add_right (sum_le_sum fun a ha => ?_)
    refine mul_le_mul_of_nonpos_left ?_ ?_
    · apply binTest_mono p.property.1 p.property.2
      intro j
      by_cases hj : j≤k
      · simp [hj,hj.trans hkn]
      · by_cases hj' : j≤n <;> simp [hj,hj']
    · apply sub_nonpos.mpr
      exact_mod_cast (GAt_falls ⟨a,mem_range.mp ha⟩)
  rw [integral_add (integrable_const _) (integrable_finsetSum (f := f) (range 10) (fun a _ => hfg a)),
    integral_finsetSum _ (fun a _ => hfg a),integral_const,probReal_univ,one_smul] at hCap
  refine hCap.trans ?_
  unfold tailUpper
  push_cast
  apply add_le_add_right (sum_le_sum fun a ha => ?_)
  rw [show (∫ p,f a p ∂ν.toMeasure) =
      (G' (a+1)-G' a)*(∫ p,waitTail p.val k (a+1) ∂ν.toMeasure) from integral_const_mul _ _]
  refine mul_le_mul_of_nonpos_left (waitTail_integral_lower ρ hρ hα hL hU
    (by have := mem_range.mp ha; omega) k) (sub_nonpos.mpr ?_)
  change (GAt (a+1):ℝ) ≤ (GAt a:ℝ)
  exact_mod_cast (GAt_falls ⟨a,mem_range.mp ha⟩)

theorem rowBound_tail (k : ℕ) (hk : k<10) :
    rowBound (k+1) =
      3*alphaNumerators.hi*((boundAt k).2.hi:ℚ)/(alphaScale*orbitScale*vInt k) * tailUpper k := by
  unfold rowBound tailUpper GAt vInt boundAt
  rw [Nat.add_sub_cancel]
  rw [min_eq_left (show k≤9 by omega),range_map_sum_fin]
  congr 1
  rw [Fin.sum_univ_eq_sum_range
      (fun a => (G.getD (a+1) 0-G.getD a 0) * (bern (a+1) (fun j => if j<k+1 then 1 else 0) 0).1)]
  have hw : witness.getD k 1 = witness.getD k 0 := by
    have hs : k<witness.length := by simpa [witness] using hk
    rw [← List.getElem_eq_getD (h:=hs) 1, ← List.getElem_eq_getD (h:=hs) 0]
  rw [hw]

/-- The uniform reported ratio is already a theorem about the genuine
Poisson-arm stopping rows, conditional on the selected prior box only. -/
theorem transverseRow_checked {α : ℝ} (ρ : Law) (hρ : InOrbitLimits ρ)
    (hreg : Response.SAT.Regular ρ) (hα : 0≤α)
    (hL : (alphaNumerators.lo:ℝ)/(alphaScale:ℝ) ≤ α)
    (hU : α ≤ (alphaNumerators.hi:ℝ)/(alphaScale:ℝ))
    (n : ℕ) :
    3*α*(lawMoment ρ (n+1)) *
      transverseRow (Response.SAT.armPrior (3*α/2) ρ) n / (vInt n:ℝ) ≤
      (960524939881:ℝ)/10^12 := by
  let ν := Response.SAT.armPrior (3*α/2) ρ
  let k := min n 9
  have hk : k<10 := by unfold k; omega
  have hk' : k≤n := min_le_left _ _
  have hv : (0:ℝ) < (vInt n:ℝ) := by exact_mod_cast vInt_pos n
  have hv' : vInt n = vInt k := by unfold vInt k; rw [min_assoc,min_self]
  obtain ⟨hmem,hidx,_,_,_⟩ := boxData_checked ⟨k,by omega⟩
  have hB := hρ (boundAt k) hmem
  change (boundAt k).2.Holds orbitScale (Response.SATModel.moment ρ (boundAt k).1) at hB
  rw [show (boundAt k).1=k+1 from hidx] at hB
  have hM : lawMoment ρ (n+1) ≤ ((boundAt k).2.hi:ℝ)/(orbitScale:ℝ) := by
    refine (show Response.SATModel.moment ρ (n+1) ≤ Response.SATModel.moment ρ (k+1) from
      moment_antitone ρ (by omega)).trans ?_
    have hD : (0:ℝ)<orbitScale := by exact_mod_cast (show (0:ℤ)<orbitScale by decide)
    exact (le_div_iff₀ hD).mpr (by simpa [mul_comm] using hB.2)
  have hR := transverseRow_le ρ hρ hreg hα hL hU n k hk'
  have hz := transverseRow_nonneg ν n
  have hp : 0 ≤ lawMoment ρ (n+1) := (Response.SATModel.moment_mem ρ _).1
  have hm' := mul_le_mul (mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ)≤3))
    hM hp (mul_nonneg (by norm_num) (hα.trans hU))
  have hz' := mul_le_mul hm' hR hz ((mul_nonneg (mul_nonneg (by norm_num) hα) hp).trans hm')
  have hcert := (List.all_eq_true.mp output_bound_checked) k (List.mem_range.mpr hk)
  change decide (rowBound (k+1) ≤ (960524939881:ℚ)/10^12) = true at hcert
  have hcert' : (rowBound (k+1):ℝ) ≤ (960524939881:ℝ)/10^12 := by
    have hc : rowBound (k+1) ≤ (960524939881:ℚ)/(10:ℚ)^12 := of_decide_eq_true hcert
    have hc' := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at hc'
    exact hc'
  rw [rowBound_tail k hk] at hcert'
  push_cast at hcert'
  have hcomb := div_le_div_of_nonneg_right hz' hv.le
  rw [hv'] at hcomb
  refine (show 3*α*(lawMoment ρ (n+1))*transverseRow ν n / (vInt n:ℝ) ≤ _ from
    by simpa only [hv'] using hcomb).trans ?_
  convert hcert' using 1
  ring

end Response.SATSign.Schur

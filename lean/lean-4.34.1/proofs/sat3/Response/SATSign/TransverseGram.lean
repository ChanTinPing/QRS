module

public import Response.SATSign.SchurResponse
@[expose] public section

namespace Response.SATSign.Schur
open Finset MeasureTheory Response.ER

/-- Zero-based form of the J=1 normalized matrix: row a is a+1 trials
after reserving one successful labelled block, column k is k+1 retained. -/
noncomputable def thinning (ν : Law) (a k : ℕ) : ℝ :=
  ∫ p, waitMass p.val k a ∂ν.toMeasure

theorem thinning_nonneg (ν : Law) (a k : ℕ) : 0 ≤ thinning ν a k := by
  apply integral_nonneg
  intro p
  exact waitMass_nonneg p.property.1 p.property.2 _ _

theorem thinning_zero (ν : Law) {a k : ℕ} (h : a < k) : thinning ν a k = 0 := by
  simp [thinning,waitMass,binMass,Nat.choose_eq_zero_of_lt h]

theorem thinning_continuous (a k : ℕ) : Continuous (fun p : UnitInterval => waitMass p.val k a) := by
  unfold waitMass binMass
  fun_prop

theorem armRow_as_sum (ν : Law) (a : ℕ) :
    armRow ν a = ∑ k ∈ range (a+1), thinning ν a k * (vInt k:ℝ) := by
  unfold armRow binTest thinning
  simp_rw [mul_sum]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with p
    unfold waitMass
    ring
  · intro k _
    have hb : Continuous (fun p : UnitInterval => binMass p.val a k) := by
      unfold binMass
      fun_prop
    exact Response.SAT.compact_int (continuous_subtypeVal.mul (continuous_const.mul hb))

theorem thinning_sum_le (ν : Law) (a d : ℕ) :
    (∑ k ∈ range d, thinning ν a k * (vInt k:ℝ)) ≤ armRow ν a := by
  rw [armRow_as_sum]
  by_cases h : d≤a+1
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun k _ _ =>
      mul_nonneg (thinning_nonneg _ _ _) (Int.cast_nonneg (vInt_pos k).le))
  · apply le_of_eq
    exact (sum_subset (range_mono (by omega)) (fun k _ hk => by
      simp only [mem_range] at hk
      rw [thinning_zero ν (by omega),zero_mul])).symm

theorem thinning_tail_le (ν : Law) (hν : ∀ᵐ p ∂ν.toMeasure, 0 < p.val) (d n : ℕ) :
    (∑ a ∈ range d, thinning ν a n * armRow ν a) ≤ transverseRow ν n := by
  have hi (a) : Integrable (fun p : UnitInterval => waitMass p.val n a * armRow ν a) ν.toMeasure :=
    Response.SAT.compact_int ((thinning_continuous a n).mul continuous_const)
  simp only [thinning,← integral_mul_const]
  rw [← integral_finsetSum _ (fun a _ => hi a)]
  apply integral_mono_ae (integrable_finsetSum _ (fun a _ => hi a)) (transverseRow_integrable ν hν n)
  filter_upwards [hν] with p hp
  let g := fun a => waitMass p.val n a*armRow ν a
  have hgn (a) : 0≤g a := mul_nonneg (waitMass_nonneg hp.le p.property.2 _ _) (armRow_nonneg ν a)
  have hg : Summable g := Summable.of_nonneg_of_le hgn (fun a => mul_le_mul_of_nonneg_left
    (armRow_antitone ν (Nat.zero_le a)) (waitMass_nonneg hp.le p.property.2 _ _))
    (((waitMass_hasSum hp p.property.2 n).summable).mul_right (armRow ν 0))
  exact hg.sum_le_tsum _ (fun a _ => hgn a)

noncomputable def thinningGram (ν : Law) (d : ℕ) (i j : ℕ) : ℝ :=
  ∑ a ∈ range d, thinning ν a i * thinning ν a j

theorem thinningGram_nonneg (ν : Law) (d i j : ℕ) :
    0≤thinningGram ν d i j := sum_nonneg (fun _ _ =>
      mul_nonneg (thinning_nonneg _ _ _) (thinning_nonneg _ _ _))

theorem thinningGram_symm (ν : Law) (d i j : ℕ) :
    thinningGram ν d i j=thinningGram ν d j i := by unfold thinningGram; simp [mul_comm]

theorem thinningGram_le (ν : Law) (hν : ∀ᵐ p ∂ν.toMeasure, 0 < p.val) (d s i : ℕ) :
    (∑ j : Fin s, thinningGram ν d i j * (vInt j:ℝ)) ≤ transverseRow ν i := by
  unfold thinningGram
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (thinning_nonneg ν a i)).trans
    (thinning_tail_le ν hν d i)
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => thinning ν a j*(vInt j:ℝ))]
  exact thinning_sum_le ν a s

/-- No stationarity is needed for this genuine transverse Gram estimate.
As in the paper, arbitrary finite row and column restrictions have the same
Schur constant before passing to a Hilbert-space completion. -/
theorem transverseGram_certificate {α : ℝ} (ρ : Law) (hρ : InOrbitLimits ρ)
    (hreg : Response.SAT.Regular ρ) (hα : 0≤α)
    (hL : (alphaNumerators.lo:ℝ)/(alphaScale:ℝ) ≤ α)
    (hU : α ≤ (alphaNumerators.hi:ℝ)/(alphaScale:ℝ))
    (d s : ℕ) (f : Fin s → ℝ) :
    let ν := Response.SAT.armPrior (3*α/2) ρ
    let B := fun i j : Fin s => (3*α)*Real.sqrt (lawMoment ρ (i.val+1)) *
        thinningGram ν d i j * Real.sqrt (lawMoment ρ (j.val+1))
    (∑ i,∑ j,B i j*f i*f j) ≤ ((960524939881:ℝ)/10^12) * ∑ i,(f i)^2 := by
  let ν := Response.SAT.armPrior (3*α/2) ρ
  let c := fun i : Fin s => lawMoment ρ (i.val+1)
  let B := fun i j : Fin s => (3*α)*Real.sqrt (c i) * thinningGram ν d i j * Real.sqrt (c j)
  let w := fun i : Fin s => if c i=0 then 1 else (vInt i:ℝ)/Real.sqrt (c i)
  have hν : ∀ᵐ p ∂ν.toMeasure, 0 < p.val := positive_arm hreg _
  have hc (i) : 0≤c i := (Response.SATModel.moment_mem ρ _).1
  have hS (i) : 0≤Real.sqrt (c i) := Real.sqrt_nonneg _
  have hw (i) : 0<w i := by
    unfold w
    split_ifs with hi
    · norm_num
    · exact div_pos (Int.cast_pos.mpr (vInt_pos _)) (Real.sqrt_pos.2 (lt_of_le_of_ne (hc i) (Ne.symm hi)))
  have hrr (i j) : 0 ≤ B i j := mul_nonneg (mul_nonneg (mul_nonneg
    (by positivity) (hS i)) (thinningGram_nonneg _ _ _ _)) (hS j)
  have hs (i j) : B i j = B j i := by unfold B; rw [thinningGram_symm ν d i j]; ring
  have hq : 0≤(960524939881:ℝ)/10^12 := by norm_num
  refine weighted_schur B w f _ hw hrr hs (fun i => ?_)
  by_cases hi : c i=0
  · simp [B,hi,w,hq]
  · have hsi : 0<Real.sqrt (c i) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hc i) (Ne.symm hi))
    have hSr (j) : Real.sqrt (c j)*w j ≤ (vInt j:ℝ) := by
      unfold w
      split_ifs with hz
      · simp [hz,Int.cast_nonneg (vInt_pos _).le]
      · rw [mul_div_cancel₀ (vInt j:ℝ) (Real.sqrt_pos.mpr (lt_of_le_of_ne (hc j) (Ne.symm hz))).ne']
    have hL1 :
        (∑ j,B i j*w j) ≤
        (3*α)*Real.sqrt (c i) * ∑ j : Fin s, thinningGram ν d i j*(vInt j:ℝ) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      unfold B
      simp only [← mul_assoc] 
      calc
        _ = (3*α*Real.sqrt (c i)*thinningGram ν d i j)*(Real.sqrt (c j)*w j) := by ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_left (hSr j)
            (mul_nonneg (mul_nonneg (show 0≤3*α by positivity) (hS i)) (thinningGram_nonneg _ _ _ _))
    refine hL1.trans ((mul_le_mul_of_nonneg_left (thinningGram_le ν hν d s i)
      (mul_nonneg (by positivity) (hS i))).trans ?_)
    unfold w
    rw [ite_eq_right hi,← mul_div_assoc]
    apply (le_div_iff₀ hsi).mpr
    rw [show (3*α*Real.sqrt (c i)*transverseRow ν i)*Real.sqrt (c i) =
        3*α*c i*transverseRow ν i from by
      rw [show (3*α*Real.sqrt (c i)*transverseRow ν i)*Real.sqrt (c i) =
         3*α*(Real.sqrt (c i))^2*transverseRow ν i by ring,Real.sq_sqrt (hc i)]]
    exact (div_le_iff₀ (Int.cast_pos.mpr (vInt_pos _))).mp
      (transverseRow_checked ρ hρ hreg hα hL hU i)

end Response.SATSign.Schur

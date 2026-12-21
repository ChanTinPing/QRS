module

public import TrueFourCycleRestoreRawEndpoint
public import TrueFourCycleRestoreDiamondWhp
public import TrueFourCycleRestoreChordScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival.Timeline
noncomputable section

def restoreNominalOrderedDiamonds (n : ℕ) : ℝ :=
  (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)*(t4CutP n)^5

def restoreNominalChordAmplitude (n : ℕ) : ℝ :=
  (4/3:ℝ)*(1/Real.sqrt (2*lowerCommonD n))^5

theorem restore_nominal_ordered_diamond_bound (n : ℕ) (hn : 12≤n) :
    0≤restoreNominalOrderedDiamonds n ∧
      restoreNominalOrderedDiamonds n≤restoreDiamondNorm n := by
  have hN : (12:ℝ)≤n := by exact_mod_cast hn
  have hN0 : (0:ℝ)≤n := by linarith
  have hp : 0<t4CutP n := (restore_cut_fraction_bounds n hn).2.1
  have h1 : 0≤(n:ℝ)-1 := by linarith
  have h2 : 0≤(n:ℝ)-2 := by linarith
  have h3 : 0≤(n:ℝ)-3 := by linarith
  unfold restoreNominalOrderedDiamonds restoreDiamondNorm
  refine ⟨by positivity,?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp.le _)
  calc
    _ ≤ (n:ℝ)*n*n*n := by gcongr <;> linarith
    _ = _ := by ring

/-- One-sided target: the lower benchmark needs no two-sided comparison of
    either nominal ordered census. Using n⁴ instead of the falling factorial
    in concentration is harmless *in this lower-bound direction*. -/
theorem restore_raw_lower_of_shape_budget (n : ℕ) (hn : 12≤n)
    (Raw Count Amp err : ℝ)
    (hCount : (999/1000:ℝ)*restoreDiamondNorm n≤Count)
    (hAmp : (999/1000:ℝ)*restoreNominalChordAmplitude n≤Amp)
    (hErr : err≤restoreOrderedCapacity n (restoreNominalCenter n)/120)
    (hExp : 2*Count*Amp-err≤Raw) :
    ((8/3:ℝ)-1/60)*restoreOrderedCapacity n (restoreNominalCenter n)≤Raw := by
  let Cap := restoreOrderedCapacity n (restoreNominalCenter n)
  let J := restoreNominalOrderedDiamonds n
  let A := restoreNominalChordAmplitude n
  have hA : 0≤A := by unfold A restoreNominalChordAmplitude; positivity
  obtain ⟨hJ,hJn⟩ := restore_nominal_ordered_diamond_bound n hn
  have hNC : (999/1000:ℝ)*J≤Count := (mul_le_mul_of_nonneg_left hJn (by norm_num)).trans hCount
  have hAmp0 : 0≤Amp := (mul_nonneg (by norm_num) hA).trans hAmp
  have hJC : 2*J*A=(8/3:ℝ)*Cap := restore_ordered_nominal_coefficient n hn
  have hCap : 0≤Cap := by
    have hJA : 0≤2*J*A := by positivity
    linarith only [hJA,hJC]
  have hProd : ((999/1000:ℝ)^2)*(8/3:ℝ)*Cap≤2*Count*Amp := by
    calc
      _ = (999/1000:ℝ)^2*(2*J*A) := by rw [hJC]; ring
      _ = 2*(((999/1000:ℝ)*J)*((999/1000:ℝ)*A)) := by ring
      _ ≤ 2*(Count*Amp) := mul_le_mul_of_nonneg_left
        (mul_le_mul hNC hAmp (mul_nonneg (by norm_num) hA) ((mul_nonneg (by norm_num) hJ).trans hNC))
        (by norm_num)
      _ = _ := by ring
  change ((8/3:ℝ)-1/60)*Cap≤Raw
  have hNum : (8/3:ℝ)-1/60 ≤ (999/1000:ℝ)^2*(8/3)-1/120 := by norm_num
  linarith only [mul_le_mul_of_nonneg_right hNum hCap,hErr,hProd,hExp]

end
end JSP960.TrueFourCycle

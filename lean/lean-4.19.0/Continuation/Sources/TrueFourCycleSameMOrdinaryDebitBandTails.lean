module

public import TrueFourCycleSameMOrdinaryDebitBands
public import TrueFourCycleSameMOrdinaryNominalWindow
@[expose] public section

/-! Outer Markov/finite-band interface. All signed per-step hypotheses
remain explicit; no signed path sector is assumed to coincide with
the whole physical drift. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

def ordinaryThickBand (n : ℕ) : Finset ℕ :=
  Ico (actualCut (1/4:ℝ) n) (ordinaryQuarterJoin n)

def ordinaryThinBand (n : ℕ) : Finset ℕ :=
  Ico (ordinaryQuarterJoin n) (lowerCommonSteps n)

/-- Each band quote is attached to the same literal chronological
chain, guard, nominal center and base. It contains a true per-step
one-sided input and a separate scalar bill. -/
def ordinaryActualBandBudget (r : ℕ) (a : ℝ) (base : Offer) (I : ℕ→Finset ℕ)
    (B : ℕ→ℕ→ℝ) : Prop :=
  (∀ᶠ n : ℕ in atTop,∀ i∈I n,ordinaryNativeStepLower n r a base (ordinaryNominalCenter n) i (B n i)) ∧
  Tendsto (fun n : ℕ=>(∑ i∈I n,B n i)/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0)

theorem ordinary_band_series_tendsto_power (I : ℕ→Finset ℕ) (B : ℕ→ℕ→ℝ)
    (C z : ℝ) (hz : z<(3/2:ℝ))
    (hNonneg : ∀ᶠ n : ℕ in atTop,0≤∑ i∈I n,B n i)
    (hPower : ∀ᶠ n : ℕ in atTop,(∑ i∈I n,B n i)≤C*(n:ℝ)^z) :
    Tendsto (fun n : ℕ=>(∑ i∈I n,B n i)/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  have hcast := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hLim := ((tendsto_rpow_neg_atTop (sub_pos.mpr hz)).comp hcast).const_mul C
  simp only [mul_zero] at hLim
  refine squeeze_zero' ?_ ?_ hLim
  · filter_upwards [hNonneg] with n hNonneg
    exact div_nonneg hNonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [hPower,eventually_ge_atTop (1:ℕ)] with n hPower hn
    have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    refine (div_le_div_of_nonneg_right hPower (Real.rpow_nonneg hN.le _)).trans_eq ?_
    change C*(n:ℝ)^z/(n:ℝ)^(3/2:ℝ)=C*(n:ℝ)^(-(3/2-z))
    rw [show -(3/2-z)=z-3/2 by ring,Real.rpow_sub hN]
    ring

theorem ordinary_actual_band_budget_of_power (r : ℕ) (a : ℝ) (base : Offer)
    (I : ℕ→Finset ℕ) (B : ℕ→ℕ→ℝ) (C z : ℝ) (hz : z<(3/2:ℝ))
    (hStep : ∀ᶠ n : ℕ in atTop,∀ i∈I n,
      ordinaryNativeStepLower n r a base (ordinaryNominalCenter n) i (B n i))
    (hPower : ∀ᶠ n : ℕ in atTop,(∑ i∈I n,B n i)≤C*(n:ℝ)^z) :
    ordinaryActualBandBudget r a base I B := by
  refine ⟨hStep,ordinary_band_series_tendsto_power I B C z hz ?_ hPower⟩
  filter_upwards [hStep] with n hStep
  exact sum_nonneg (fun i hi=>(hStep i hi).1)

theorem ordinary_post_quarter_debit_small_of_actual_bands (r : ℕ) (a : ℝ) (base : Offer)
    (Bthick Bthin : ℕ→ℕ→ℝ)
    (hThick : ordinaryActualBandBudget r a base ordinaryThickBand Bthick)
    (hThin : ordinaryActualBandBudget r a base ordinaryThinBand Bthin) :
    ordinaryPostQuarterDebitSmall r a base := by
  obtain ⟨hThick,hThickLimit⟩ := hThick
  obtain ⟨hThin,hThinLimit⟩ := hThin
  have hLim := hThickLimit.add hThinLimit
  simp only [add_zero] at hLim
  unfold ordinaryPostQuarterDebitSmall
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hLim
  · rw [ordinary_native_window_debit_eq_Ico]
    exact div_nonneg (ordinary_native_debit_on_nonnegative n r a base _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [hThick,hThin,eventually_ge_atTop (1:ℕ)] with n hThick hThin hn
    obtain ⟨hAJ,hJH⟩ := ordinary_actual_quarter_join_order n hn
    have H := ordinary_native_window_debit_le_two_actual_bands n r (actualCut (1/4:ℝ) n)
      (ordinaryQuarterJoin n) a base (ordinaryNominalCenter n) (Bthick n) (Bthin n) hAJ hJH hThick hThin
    exact (div_le_div_of_nonneg_right H (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq
      (by simp only [add_div,ordinaryThickBand,ordinaryThinBand])

/-- The random quarter initializer, Taylor bracket, and Markov upper
tail are already in the old endpoint. This supplies its exact window
debit, without charging the earlier [0,.25) segment. -/
theorem ordinary_actual_nominal_private_guarded_tail_of_bands {a v : ℝ} (ha : 0<a)
    (ha' : a/4≤2*sharedCutEta) (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000)
    (r : ℕ) (base : Offer) (Bthick Bthin : ℕ→ℕ→ℝ)
    (hThick : ordinaryActualBandBudget r a base ordinaryThickBand Bthick)
    (hThin : ordinaryActualBandBudget r a base ordinaryThinBand Bthin)
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (ordinaryNativePrefixPrivateBad n r (lowerCommonSteps n) a base
        (ordinaryNominalCenter n) (ε*(n:ℝ)^(3/2:ℝ)))) atTop (𝓝 0) :=
  ordinary_actual_nominal_private_guarded_tail ha ha' hv hv' r base
    (ordinary_post_quarter_debit_small_of_actual_bands r a base Bthick Bthin hThick hThin) ε hε

#print axioms ordinary_actual_band_budget_of_power
#print axioms ordinary_post_quarter_debit_small_of_actual_bands
#print axioms ordinary_actual_nominal_private_guarded_tail_of_bands
end
end JSP960.TrueFourCycle

module

public import BookJointSurvivalPaddedPrefixSpread
@[expose] public section

/-! Use the padded density only to parameterize the numerical ledger.
The physical cavity is still calibrated at the exact accepted-cut
host density. The deterministic inequalities below transport all
bounds to the inflated parameter with a tiny additional root error. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookPrivateCavity
open scoped BigOperators

theorem padded_weight_upper {d t s : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (hs : 1 ≤ s) :
    weight d t ≤ s^2*weight (s^2*d) t := by
  have hs0 : 0 ≤ s := by linarith
  have hSs : 1 ≤ s^2 := by nlinarith [sq_nonneg (s-1)]
  have h0 : 0 < 1+2*d*t := by positivity
  have h1 : 0 < 1+2*(s^2*d)*t := by positivity
  have h : 1+2*(s^2*d)*t ≤ s^2*(1+2*d*t) := by nlinarith only [hSs]
  unfold weight
  rw [← one_div,← one_div,mul_one_div]
  exact (div_le_div_iff₀ h0 h1).mpr (by simpa only [one_mul] using h)

theorem padded_benchmark_upper {d t s : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (hs : 1 ≤ s) :
    benchmark d t ≤ s*benchmark (s^2*d) t := by
  have hs0 : 0 ≤ s := by linarith
  have hSs : 1 ≤ s^2 := by nlinarith [sq_nonneg (s-1)]
  have h0 : 0 < 1+2*d*t := by positivity
  have h1 : 0 < 1+2*(s^2*d)*t := by positivity
  have h : 1+2*(s^2*d)*t ≤ s^2*(1+2*d*t) := by nlinarith only [hSs]
  unfold benchmark
  rw [← one_div,← one_div,mul_one_div]
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 h0) (Real.sqrt_pos.2 h1)).mpr
  have hMul : Real.sqrt (s^2*(1+2*d*t)) = s*Real.sqrt (1+2*d*t) := by
    rw [Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs0]
  rw [one_mul,← hMul]
  exact Real.sqrt_le_sqrt h

noncomputable def paddedCavityError (eta s : ℝ) : ℝ := (1+eta)*s-1

theorem paddedCavityError_nonneg {eta s : ℝ} (he : 0 ≤ eta) (hs : 1 ≤ s) :
    0 ≤ paddedCavityError eta s := by
  unfold paddedCavityError
  have hs0 : 0 ≤ s := by linarith
  nlinarith [mul_nonneg he hs0]

theorem BannedPrivateUpper.padded {g : Graph} {os : List Offer} {L D J : ℕ} {d eta s : ℝ}
    (h : BannedPrivateUpper g os L D d eta J) (hd : 0 ≤ d) (he : 0 ≤ eta) (hs : 1 ≤ s) :
    BannedPrivateUpper g os L D (s^2*d) (paddedCavityError eta s) J := by
  intro ban hban
  obtain ⟨hS,hP⟩ := h ban hban
  constructor
  · intro e
    exact (hS e).trans (by
      calc
        _ ≤ (1+eta)*(s*benchmark (s^2*d) 1) :=
          mul_le_mul_of_nonneg_left (padded_benchmark_upper hd (by norm_num) hs) (by positivity)
        _ = _ := by unfold paddedCavityError; ring)
  · intro e f hNe T hT hf₁ hf₂ t ht
    refine (hP e f hNe T hT hf₁ hf₂ t ht).trans ?_
    calc
      _ ≤ (1+eta)^2*(s^2*weight (s^2*d) t) :=
        mul_le_mul_of_nonneg_left (padded_weight_upper hd ht.1 hs) (by positivity)
      _ = _ := by unfold paddedCavityError; ring

theorem SeedPrivateUpper.padded {g : Graph} {F : Finset Edge} {os : List Offer} {L D : ℕ}
    {hF : F ⊆ g.toFinset} {d eta s : ℝ} (h : SeedPrivateUpper hF os L D d eta)
    (hd : 0 ≤ d) (he : 0 ≤ eta) (hs : 1 ≤ s) :
    SeedPrivateUpper hF os L D (s^2*d) (paddedCavityError eta s) := by
  intro tag
  refine (h tag).trans ?_
  calc
    _ ≤ (1+eta)*(s*benchmark (s^2*d) 1) :=
      mul_le_mul_of_nonneg_left (padded_benchmark_upper hd (by norm_num) hs) (by positivity)
    _ = _ := by unfold paddedCavityError; ring

theorem padded_density_calibration {n p s d : ℝ} (h : d = n*p^2) :
    s^2*d = n*(p*s)^2 := by rw [h]; ring

end JSP960.BookJointSurvival.Timeline


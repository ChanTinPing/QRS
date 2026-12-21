module

public import TerminalDegreeNativeThirdJetEnvelope
public import TerminalDegreeNativeMovingStripeFeasible
@[expose] public section

/-! Polynomial third-jet losses are absorbed against the actual
moving-stripe error with a spare copy of that error. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

theorem native_third_scaled_exponents (p X : ℝ) (d : ℕ) :
    nativeThirdJetF (p*X^d)=(200000000000:ℝ)*p^11*X^(11*d) ∧
    nativeThirdJetF2 (p*X^d)=(400000000000000000:ℝ)*p^15*X^(15*d) := by
  constructor
  · have h (P : ℝ) : nativeThirdJetF P=200000000000*P^11 := by
      unfold nativeThirdJetF nativeThirdJetQ; ring
    rw [h,mul_pow,←pow_mul,Nat.mul_comm d,mul_assoc]
  · have h (P : ℝ) : nativeThirdJetF2 P=400000000000000000*P^15 := by
      unfold nativeThirdJetF2 nativeThirdJetF nativeThirdJetQ; ring
    rw [h,mul_pow,←pow_mul,Nat.mul_comm d,mul_assoc]

set_option maxHeartbeats 3200000 in
theorem native_moving_stripe_inverse_absorbed (v c ε : ℝ) (K : ℕ) (hc : 0≤c) (hε : 0<ε)
    (hK : v*(K:ℝ)<canonicalBFLGamma) :
    ∀ᶠ n : ℕ in atTop,∀ i≤lowerCommonSteps n,
      let X := (n:ℝ)^v
      let h := sharedBFLD n i
      let δ := nativeDegreeMovingStripe n i
      c*X^K/h≤ε*δ := by
  filter_upwards [native_moving_stripe_uniform_small v c ε K hc hε hK,
    eventually_ge_atTop (12:ℕ)] with n hSmall hn
  intro i hi X h δ
  obtain ⟨hh,_,_,hδ,_⟩ := native_moving_stripe_pointwise n hn i hi
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hX0 : 0≤X := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hs0 : 0≤1/√h := by positivity
  have hδ0 : 0≤δ := hs0.trans hδ
  have hδ2 : 1/h≤δ^2 := by
    have h₂ := pow_le_pow_left₀ hs0 hδ 2
    rwa [div_pow,one_pow,sq_sqrt hh0.le] at h₂
  have hB := hSmall i hi
  change c*X^K*(δ+1/√h)≤ε at hB
  have hcX : 0≤c*X^K := mul_nonneg hc (pow_nonneg hX0 _)
  have hB' : c*X^K*δ≤ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs0) hcX).trans hB
  have hM := mul_le_mul_of_nonneg_right hB' hδ0
  calc
    _ = (c*X^K)*(1/h) := by rw [mul_one_div]
    _ ≤ (c*X^K)*δ^2 := mul_le_mul_of_nonneg_left hδ2 hcX
    _ ≤ ε*δ := by simpa only [mul_assoc,pow_two] using hM

theorem native_third_mixed_envelope_absorbed (v c ε p : ℝ) (K d : ℕ)
    (hc : 0≤c) (hp : 0≤p) (hε : 0<ε)
    (hK : v*((K:ℝ)+15*(d:ℝ))<canonicalBFLGamma) :
    ∀ᶠ n : ℕ in atTop,∀ i≤lowerCommonSteps n,
      let X := (n:ℝ)^v
      let h := sharedBFLD n i
      let δ := nativeDegreeMovingStripe n i
      c*X^K*(nativeThirdJetF2 (p*X^d)/h)≤ε*δ := by
  let A : ℝ := (400000000000000000:ℝ)*p^15
  have hA : 0≤A := by unfold A; positivity
  have hK' : v*((K+15*d:ℕ):ℝ)<canonicalBFLGamma := by
    push_cast
    exact hK
  filter_upwards [native_moving_stripe_inverse_absorbed v (c*A) ε (K+15*d)
    (mul_nonneg hc hA) hε hK'] with n hSmall
  intro i hi X h δ
  have hE : nativeThirdJetF2 (p*X^d)=A*X^(15*d) := (native_third_scaled_exponents p X d).2
  rw [hE]
  have hB := hSmall i hi
  change c*A*X^(K+15*d)/h≤ε*δ at hB
  rw [pow_add] at hB
  exact (show _≤ε*δ from by convert hB using 1; ring)

#print axioms native_third_mixed_envelope_absorbed
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy


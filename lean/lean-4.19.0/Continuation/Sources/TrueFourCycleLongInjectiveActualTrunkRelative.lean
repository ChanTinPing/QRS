module

public import TrueFourCycleLongInjectiveTrunkCount
public import TrueFourCycleLongInjectiveRelativeFlatLinear
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Relative error of the physical common trunk on the literal
sharp accepted stripe, with all old labels guarded at every step. -/
theorem longInjective_actual_trunk_count_relative
    (N : ℕ) (hn : 12≤N) (z : TrackingState) (hi : z.index≤sharedBFLH N)
    (hz : physicalCompleteStateOK N z) (hStripe : longInjectiveStripe N z)
    (hδ : 0≤longInjectiveDelta N z.index) (e : Edge) (he : e∈z.graph)
    (k : ℕ) :
    let h := sharedBFLD N z.index
    let ε := longInjectiveDelta N z.index+((k+3:ℕ):ℝ)/h
    let T := liveProposals (physicalCompleteOffers N) z.graph
    let C := (longInjectiveLastBirthRoster T k e none ({e.1,e.2}:Finset ℕ)).card
    ((k+1:ℕ):ℝ)*ε≤1/2 →
    |(C:ℝ)-h*(2*h)^k|≤(2*((k+1:ℕ):ℝ)*ε)*(h*(2*h)^k) := by
  intro h ε T C hSmall
  have hh : 0<h := by
    have hn₀ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hp := longInjective_density_pos hn hi
    dsimp [h,sharedBFLD]
    positivity
  have hε : 0≤ε := add_nonneg hδ (by positivity)
  have hε₁ : ε≤1 := by
    have H : (1:ℝ)≤(k+1:ℕ) := by exact_mod_cast (show 1≤k+1 by omega)
    have HH := mul_le_mul_of_nonneg_right H hε
    rw [one_mul] at HH
    exact HH.trans (hSmall.trans (by norm_num))
  let lo := h*(1-ε)
  let up := h*(1+ε)
  have hLo : 0≤lo := mul_nonneg hh.le (sub_nonneg.mpr hε₁)
  have hUp : 0≤up := by unfold up; positivity
  have hLoss : lo≤h*(1-longInjectiveDelta N z.index)-((k+2:ℕ):ℝ)-1 := by
    unfold lo ε
    have HH : h*((k+3:ℕ):ℝ)/h=(k+3:ℕ) := mul_div_cancel_left₀ _ hh.ne'
    rw [show h*(1-(longInjectiveDelta N z.index+((k+3:ℕ):ℝ)/h)) =
      h*(1-longInjectiveDelta N z.index)-h*((k+3:ℕ):ℝ)/h by ring,HH]
    push_cast
    linarith
  have hHigh : h*(1+longInjectiveDelta N z.index)≤up := by
    unfold up
    apply mul_le_mul_of_nonneg_left _ hh.le
    unfold ε
    linarith [show 0≤((k+3:ℕ):ℝ)/h by positivity]
  have hCard := Finset.card_insert_le e.1 ({e.2}:Finset ℕ)
  simp only [Finset.card_singleton] at hCard
  obtain ⟨hLow,hHigh'⟩ := longInjective_true_trunk_count N hn z hi hz hStripe (k+2) lo up
    hLo hUp hLoss hHigh k e he none {e.1,e.2} (by omega)
  let M := h*(2*h)^k
  have HL : lo*(2*lo)^k=M*(1-ε)^(k+1) := by
    unfold lo M
    rw [show 2*(h*(1-ε))=(2*h)*(1-ε) by ring,mul_pow,pow_succ]
    ring
  have HU : up*(2*up)^k=M*(1+ε)^(k+1) := by
    unfold up M
    rw [show 2*(h*(1+ε))=(2*h)*(1+ε) by ring,mul_pow,pow_succ]
    ring
  have hM : 0≤M := by unfold M; positivity
  have H₁ := mul_le_mul_of_nonneg_left (longInjective_pow_negative_small ε hε hε₁ (k+1)) hM
  have H₂ := mul_le_mul_of_nonneg_left (longInjective_pow_positive_small ε hε (k+1) hSmall) hM
  rw [HL] at hLow
  rw [HU] at hHigh'
  have hLL : M*(1-((k+1:ℕ):ℝ)*ε) ≤ (C:ℝ) := H₁.trans hLow
  have hUU : (C:ℝ) ≤ M*(1+2*((k+1:ℕ):ℝ)*ε) := hHigh'.trans H₂
  change |(C:ℝ)-M|≤2*((k+1:ℕ):ℝ)*ε*M
  apply abs_le.mpr
  constructor
  · have hNN : 0≤(((k+1:ℕ):ℝ)*ε)*M := by positivity
    nlinarith only [hLL,hNN]
  · nlinarith only [hUU]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

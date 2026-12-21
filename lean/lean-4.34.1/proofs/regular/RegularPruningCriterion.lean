module

public import RegularInnerParameters
@[expose] public section

/-! No ordinary or planted moment hypotheses remain. The only deletion
estimate is for the extra restrictions used in the near-overlap analysis. -/
open Filter Finset Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

open Marked Equiv Real

open Residual

def Prunable (k u : ℕ) (p δ : ℝ) :=
  ∀ (τ : (n : ℕ) → socket n (u+2) → socket n (u+2)),
    (∀ᶠ n in admissible (u+2), Function.Involutive (τ n) ∧ ∀ i, τ n i ≠ i) →
    ∀ η, Tendsto η (admissible (u+2)) (𝓝 0) → 0 < singleConstant k (u+1) p →
      Normalized τ Prod.swap portPair (singleTilt k (u+1) p η) (starLaw p) →
      ∀ (j : ℕ) (ρ : ℝ), 0 < ρ →
        ∃ good, smallLoss τ (singleTilt k (u+1) p η) good ∧ Cut k (u+1) j p δ ρ τ η good

set_option maxHeartbeats 800000 in
theorem colourable_of_pruning {δ : ℝ} (hd : 0 < δ) (tiny : 5*δ ≤ 1/10^22) :
    ∀ᶠ k : ℕ in atTop, ∀ u p, Twin.RateWindow k (u+2) p → FixedInput (Fin k) (u+1) p →
      0 < 1-2*p → weightScale k (u+1) p ≤ 1 → Prunable k u p δ →
        Tendsto (cdf (u+2) k) (admissible (u+2)) (𝓝 1) := by
  have ht : 100*exp 2*δ ≤ 0.05 := by
    have e : exp 2 ≤ 9 := by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      exact (mul_le_mul exp_one_lt_three.le exp_one_lt_three.le
        (exp_pos _).le (by norm_num)).trans (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right e hd.le,tiny]
  filter_upwards [inner_parameters hd tiny,colourable_of_density hd (by linarith only [tiny]) ht]
    with k params finish
  intro u p win g hp scale prune
  obtain ⟨hk,room,s,big,lo,hc,hc₂⟩ := params u p win g
  obtain ⟨j,ρ,pos,H⟩ := finish u p win g
  let τ := basePairing (u+2)
  have pairs := base_pairs (u+2)
  have small := bandwidth_small (u+2)
  have large := bandwidth_large (u+2)
  have first := single_normalized g hk room s win.1.1 τ pairs bandwidth small large hc
  have second := pair_normalized g hk room s win.1.1 τ pairs bandwidth small large hc₂
  have light := singleTilt_valid_light g hp scale inf_le_left small
  obtain ⟨good,loss,cut⟩ := prune τ pairs bandwidth small hc first j ρ pos
  obtain ⟨e,he,bound⟩ := packed_low g hk room s win.1.1 τ bandwidth good lo big small
    first.central (light.mono fun _ h x hx => (h x hx).1)
  obtain ⟨err,vanish,low⟩ := central_low τ bandwidth good pairs first second hc hc₂ cut he bound
  exact H ⟨τ,pairs,_,_,good,first,second,light,loss,err,vanish,low⟩

#print axioms colourable_of_pruning
end Response.Regular.PairingLimit.Planted

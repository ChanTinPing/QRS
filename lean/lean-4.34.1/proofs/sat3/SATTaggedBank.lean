module

public import SATTaggedAffine
public import SATTaggedShift
public import SATTaggedPay
@[expose] public section

/-! Integrate the rounded affine substitution only after proving its
pointwise direction on the unit interval. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset Real MeasureTheory
open Response.SAT
open Response.SATModel.Boundary (rate rate_pos)
local notation "refPrior" => Response.SATModel.Boundary.prior

theorem read_mono (L : List Nat) {f g : ℕ → ℝ}
    (h : ∀ i, f i ≤ g i) : read L f ≤ read L g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by unfold coeff;positivity)

theorem shadow_eval (Γ : ChannelLaw) (u : ℝ) (L : List Nat) :
    read L (shadow Γ u) = ∫ x : Input, rate*x.2.val*(1-x.2.val)*
      evalAt (1-x.2.val+x.2.val*u) L ∂(pair Γ).toMeasure := by
  exact (integral_eval (pair Γ).toMeasure (fun x => rate*x.2.val*(1-x.2.val))
    (fun x => 1-x.2.val+x.2.val*u) L (fun i => compact_int (by fun_prop))).symm

theorem shadow_shift (Γ : ChannelLaw) {S u : Nat} (hS : 0 < S) (hu : u ≤ S)
    (L : List Nat) :
    read (shift S u L) (fun n => r Γ (n+1)) ≤ read L (shadow Γ ((u:ℝ)/S)) := by
  have hr : (fun n => r Γ (n+1)) = shadow Γ 0 := funext fun i => (shadow_zero Γ i).symm
  rw [hr,shadow_eval,shadow_eval]
  have hcont (a : ℝ) (K : List Nat) :
      Continuous (fun x : Input => evalAt (1-x.2.val+x.2.val*a) K) := by
    induction K with
    | nil => simp only [evalAt];exact continuous_const
    | cons t K ih =>
      simp only [evalAt]
      have hv : Continuous (fun x : Input => x.2.val) := continuous_subtypeVal.comp continuous_snd
      have ha : Continuous (fun x : Input => 1-x.2.val+x.2.val*a) :=
        (continuous_const.sub hv).add (hv.mul continuous_const)
      exact continuous_const.add (ha.mul ih)
  have hf (a : ℝ) (K : List Nat) := compact_int (P:=(pair Γ).toMeasure)
    (Continuous.mul (show Continuous (fun x : Input => rate*x.2.val*(1-x.2.val)) by fun_prop)
      (hcont a K))
  refine integral_mono (hf _ _) (hf _ _) ?_
  intro x
  simp only [mul_zero,add_zero]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg rate_pos.le x.2.property.1) (sub_nonneg.mpr x.2.property.2))
  rw [show 1-x.2.val+x.2.val*((u:ℝ)/S) =
    (u:ℝ)/S+(1-(u:ℝ)/S)*(1-x.2.val) by ring]
  exact shift_le hS hu (sub_nonneg.mpr x.2.property.2) L

theorem bulk {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hm : 0.393 ≤ mixed Γ 2 0) {S u : Nat} (hS : 0 < S) (hu : u ≤ S)
    (hu' : 0 < u) {s b : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hb₀ : 0 ≤ b)
    (hb : b ≤ highBluePsi (r Γ 1))
    (h₁ : ((u:ℝ)/S)*s ≤ firstGap (r Γ 1) (r Γ 2))
    (h₂ : ((u:ℝ)/S)*firstGap (r Γ 1) (r Γ 2) ≤ secondGap (r Γ 1) (r Γ 2))
    (L : List Nat) :
    let R := fun n => r Γ (n+1)
    b*((1-s)*read L R+s*read (shift S u L) R) ≤ read L (fun n => rowP Γ (n+1)) := by
  let R := fun n => r Γ (n+1)
  have h := shadow_shift Γ hS hu L
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl ((1-s)*read L R)) (mul_le_mul_of_nonneg_left h hs.1)) hb₀) ?_
  unfold read
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hh := mul_le_mul_of_nonneg_left (shadow_le hc hm (by positivity) hs hb h₁ h₂ i)
    (show 0 ≤ coeff L i by unfold coeff;positivity)
  unfold R
  linarith only [hh]

#print axioms bulk
end Response.SATSign.Tagged.Packing
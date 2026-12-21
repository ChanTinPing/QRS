module

public import ERReverseColour
@[expose] public section

/-! Uniformity over the reverse bare label for a change of letter.
The supremum can depend on the forward half. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

def colourMean (b : Fin k) := ∑ x, halfMass hk H x * colourCharge hd hk H Γ b x
def colourTotal := ∑ b, colourMean hd hk H Γ b

theorem colourMean_nn (b : Fin k) : 0 ≤ colourMean hd hk H Γ b :=
  sum_nonneg fun _ _ => mul_nonneg (half_nn _ _ _) (colour_nn _ _ _ _ _ _)

theorem colourTotal_nn : 0 ≤ colourTotal hd hk H Γ :=
  sum_nonneg fun _ _ => colourMean_nn _ _ _ _ _

variable (fallback : Posterior (Letters hd hk H))
    (hs : Stationary hk H.ν H.U hd H.build) (cal : Calibrated Γ (priorTag hd hk H))
    (fix : Γ.toMeasure = macroUpdate hd (actual hd hk H) (reflectTag hd hk H) fallback Γ)

include hs cal fix in
theorem colour_step (b : Fin k) (x : Half H.J k) :
    halfMass hk H x * colourCharge hd hk H Γ b x ≤
      2 * forwardBill hd hk H (colourFee hd hk H Γ b) x +
      48 * (H.ν.w x.1 * deviation (H.U x.1)) := by
  let F := colourFee hd hk H Γ b
  have nn := colourFee_nn hd hk H Γ b
  have nn' := add_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (forwardBill_nn hd hk H nn x))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 48)
      (mul_nonneg (H.ν.nonneg x.1) (deviation_range (H.U x.1)).1))
  rw [colourCharge,← Gauge.scale _ _ _ (half_nn _ _ _)]
  refine sup'_le ⟨x.1,mem_univ _⟩ _ fun z _ => ?_
  by_cases ha : 0 < supply hd (baseStars hk H) (x,z,none)
  · by_cases hb : 0 < supply hd (baseStars hk H) (x,z,some b)
    · let A : Letters hd hk H := ⟨(x,z,none),ha⟩
      let B : Letters hd hk H := ⟨(x,z,some b),hb⟩
      have ok := (live_parts hd hk H A (centre (H.U x.1))).1
      have ok' := (live_parts hd hk H B (centre (H.U x.1))).1
      have bd := edge_bounds hd hk H hs A.val ok
      have pos : 0 < halfMass hk H A.val.2 := pos_of_mul_pos_right
        (pos_of_mul_pos_right (A.property.trans_le bd.2) (by norm_num)) (half_nn _ _ _)
      obtain ⟨c,hc⟩ := anchor_change hd hk H A B rfl
      have pay := charge_step hd hk H Γ fallback hs cal fix A B hc (switchFee hd hk H Γ b z)
        (fun t h w => (switchFee_eq hd hk H Γ b z t h w).symm.le)
      have cap := incident_cap hd hk H A.val ok (switchFee hd hk H Γ b z) F nn
        (switchFee_le hd hk H Γ b z x.2 ok')
      apply le_of_mul_le_mul_right _ pos
      change halfMass hk H A.val.1 * charge hd hk H Γ A.val B.val * _ ≤ _
      rw [mul_right_comm]
      refine (mul_le_mul_of_nonneg_right bd.1 (charge_nn _ _ _ _ _ _)).trans (pay.trans ?_)
      refine (add_le_add_left cap _).trans_eq ?_
      unfold F
      change _ + _ * (H.ν.w x.1 * deviation (H.U x.1)) = _
      ring
    simp only [charge,dite_eq_left ha,dite_eq_right hb,mul_zero]
    exact nn'
  simp only [charge,dite_eq_right ha,mul_zero]
  exact nn'

include hs cal fix in
theorem colourMean_step (b : Fin k) :
    colourMean hd hk H Γ b ≤
      2 * (∑ x, forwardBill hd hk H (colourFee hd hk H Γ b) x) +
      48 * (((k:ℝ)+1) * spread H) := by
  refine (sum_le_sum (s:=univ) (fun x _ => colour_step hd hk H Γ fallback hs cal fix b x)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  simp only [Half,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_option,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_sum,spread,avg]

#print axioms colourMean_step
end Response.ERLower.WordKernel

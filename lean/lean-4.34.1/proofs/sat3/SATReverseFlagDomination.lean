module

public import SATReverseFlagMeas
@[expose] public section

/-! XXVI (8): physical socket experiment. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


theorem Cell.paid_bound {U : Type} [MeasurableSpace U] {p : UnitInterval}
    {R : Bool → ProbabilityMeasure U} {q : U → UnitInterval}
    (h : Cell p R q) (i : Bool) : wt p i * |bitCost p R q i| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := h.cost_range i
  rw [abs_of_nonneg h₁]
  rcases (wt_nn p i).eq_or_lt with hz|hz
  · rw [←hz,zero_mul];norm_num
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at hi
  refine (mul_le_mul_of_nonneg_left (h₂.trans (hi.trans (sub_le_self _ zero_le_one))) hz.le).trans_eq
    (mul_inv_cancel₀ hz.ne')

theorem bit_reserve (A : VPost K ν) (B : CPost K κ) {x : Point} (hx : edgeGood A B x)
    (s : Bool) (i : Bool × Bool) :
    socketMass x.1 i * |flagBit A B s (attachBits x i)| ≤ (1-edgeX x.1 * edgeY x.1)⁻¹ := by
  rw [hx.table,socketBitLaw]
  split
  · rw [zero_mul]; exact inv_nonneg.mpr hx.pos.le
  rw [mul_right_comm _ (compat _ _)]
  refine mul_le_of_le_one_left (inv_nonneg.mpr hx.pos.le) ?_
  change wt (Vprior (vp x)) i.1 * wt (Cprior (cp x)) i.2 * _ ≤ _
  cases s
  · rw [mul_right_comm]
    exact (mul_le_of_le_one_right
      (mul_nonneg (wt_nn _ _) (abs_nonneg _)) (wt_le _ _)).trans (hx.left.paid_bound i.1)
  · rw [mul_assoc]
    exact (mul_le_of_le_one_left
      (mul_nonneg (wt_nn _ _) (abs_nonneg _)) (wt_le _ _)).trans (hx.right.paid_bound i.2)

def headReserve (x : Point) := (1-edgeX x.1)⁻¹

theorem head_reserve :
    Integrable headReserve pointLaw ∧ ∀ᵐ x ∂pointLaw, edgeX x.1 < 1 := by
  let _ : IsProbabilityMeasure Cground := by unfold Cground;infer_instance
  have hv : MeasurePreserving (fun x : Point=>Vprior (vp x)) pointLaw ρ₀.toMeasure :=
    (show MeasurePreserving Vprior Vground ρ₀.toMeasure from
      ⟨Vprior_meas,Vprior_law⟩).comp (measurePreserving_fst.comp split_socket)
  exact ⟨hv.integrable_comp_of_integrable Boundary.regular.2,
    hv.quasiMeasurePreserving.ae Boundary.regular.1⟩

theorem flagBit_int (A : VPost K ν) (B : CPost K κ) (s : Bool) :
    Integrable (flagBit A B s) edgeFlags := by
  refine ⟨(flagBit_meas A B s).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm,flag_enn _ ((flagBit_meas A B s).norm.ennreal_ofReal)]
  have hi := head_reserve.1
  have hs : HasFiniteIntegral (fun x=>∑ _i : Bool × Bool,headReserve x) pointLaw :=
    (integrable_finsetSum _ (fun i _=>hi)).hasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) ((hasFiniteIntegral_iff_norm _).mp hs)
  filter_upwards [ae_good A B,head_reserve.2] with x hx hv
  have hu : 0 < 1 - edgeX x.1 := sub_pos.mpr hv
  have hn : 0 ≤ headReserve x := inv_nonneg.mpr hu.le
  have hd : (1-edgeX x.1 * edgeY x.1)⁻¹ ≤ headReserve x  := by
    simpa only [headReserve,one_div] using one_div_le_one_div_of_le hu (sub_le_sub_left
      (mul_le_of_le_one_right (edgeX_mem x.1).1 (edgeY_mem x.1).2) 1)
  dsimp only [flagPlus]
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun _ _=>hn)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _=>hn)]
  refine Finset.sum_le_sum fun i _=>?_
  rw [←ENNReal.ofReal_mul (show 0 ≤ socketMass x.1 i from measureReal_nonneg),Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal ((bit_reserve A B hx s i).trans hd)

#print axioms flagBit_int
end Response.SATModel.ReverseReport.Cavity

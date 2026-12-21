module

public import SATReverseDecisionGap
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ} {Γ : SignedReports d}

theorem in_witness (K : Arms d) (n j : ℕ) (i : Fin 3) (a : Duo d) :
    witness n j K.familyV a i =
    ∫ w,let r := ink d w;credit j (r i)*pay n (bit (r i)) (twins (K.read false) i r)
      (a (panelTag (face i r))) ∂actualClauseSignedWordBase := by
  apply integral_congr_ae
  refine .of_forall fun w=>?_
  dsimp only [response,credit,bit,face,panelTag,bits,reportTag,Arms.familyV,parallel]
  rw [ink_shapes,ink_signal,mul_assoc]
  rfl

theorem out_witness (K : Arms d) (n j : ℕ) (i : Fin 3) (a : OutRule d) :
    witness n j K.familyC (fun z=>a z.1) i =
    ∫ w,let r := ink d w;credit j (r i)*pay n (bit (r i))
      (K.read true (r i) : Measure (Output d)) (a (reportTag (r i))) ∂actualClauseSignedWordBase := by
  apply integral_congr_ae
  refine .of_forall fun w=>?_
  dsimp only [response,credit,bit,face,panelTag,bits,reportTag,Arms.familyC,join,Arms.read]
  rw [ink_signal,mul_assoc]
  rfl

theorem in_gap (h : CountableBayes d Γ) (K : Arms d) (n j : ℕ) (i : Fin 3) {a : Duo d}
    (ha : ∀ z,Measurable (a z)) :
    |inPay h.fixed n j i (obey a i) - witness n j K.familyV a i| ≤
      scale n * (reportError h.fixed K.read false + reportError h.fixed K.read false) := by
  have h₁ := receipt_int n j i (array h.fixed i) (fun r=>obey a i (reportTag (r i)))
  have h₂ := receipt_int n j i (twins (K.read false) i) (fun r=>a (panelTag (face i r)))
  have hu := partGap_int h.fixed K false (i.succAbove 0)
  have hv := partGap_int h.fixed K false (i.succAbove 1)
  rw [inPay,in_witness,←integral_sub h₁ h₂,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hu.add hv).const_mul (scale n)) ?_).trans_eq ?_
  · filter_upwards [ink_live d] with w hw
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs,observed h n i ha _ hw]
    exact (pay_gap n j _ _ _ (ha _)).trans (mul_le_mul_of_nonneg_left (product_tv_bound ..) (scale_pos n).le)
  · simp only [Pi.add_apply,integral_const_mul,integral_add hu hv,partGap_val]

theorem out_gap (h : CountableFixed d Γ) (K : Arms d) (n j : ℕ) (i : Fin 3) {a : OutRule d}
    (ha : ∀ z,Measurable (a z)) :
    |outPay h n j a - witness n j K.familyC (fun z=>a z.1) i| ≤
      scale n * reportError h K.read true := by
  have h₁ := receipt_int n j i (fun r : Triple d=>(h.reply true (r i) : Measure (Output d)))
    (fun r=>a (reportTag (r i)))
  have h₂ := receipt_int n j i (fun r : Triple d=>(K.read true (r i) : Measure (Output d)))
    (fun r=>a (reportTag (r i)))
  rw [outPay,←(ink_preserving d i).map_eq,integral_map (ink_preserving d i).measurable.aemeasurable
    (measurable_of_countable (fun x : Letter d=>credit j x * pay n (bit x)
      (h.reply true x : Measure (Output d)) (a (reportTag x)))).aestronglyMeasurable,out_witness,←integral_sub h₁ h₂,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((partGap_int h K true i).const_mul (scale n)) ?_).trans_eq ?_
  · exact .of_forall fun w=>by rw [Real.norm_eq_abs]; exact pay_gap n j _ _ _ (ha _)
  · rw [integral_const_mul,partGap_val]

#print axioms in_gap
#print axioms out_gap
end Response.SATModel.ReverseReport.Cavity

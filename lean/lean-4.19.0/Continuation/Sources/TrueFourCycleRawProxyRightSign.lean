module

-- Unverified source: right derivative of the actual L1 sign test.
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Abs
@[expose] public section

/-! At a zero difference the right derivative of absolute value is the
absolute value of the right derivative. Thus the sign at zero is
chosen from the derivative, while either sign is compatible with the
zero difference in the triadic product inequality. -/
namespace JSP960.TrueFourCycle
open Set Filter
open scoped Topology
noncomputable section

theorem raw_proxy_right_derivative_abs_of_zero {f : ℝ→ℝ} {v t : ℝ}
    (hf : HasDerivWithinAt f v (Ici t) t) (h0 : f t = 0) :
    HasDerivWithinAt (fun s=>|f s|) |v| (Ici t) t := by
  apply HasDerivWithinAt.Ici_of_Ioi
  apply (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).2
  have h := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 hf.Ioi_of_Ici
  have hAbs := h.abs
  refine hAbs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hPos : 0 < s-t := sub_pos.mpr hs
  simp only [slope_fun_def_field,h0,abs_zero,sub_zero,abs_div,abs_of_pos hPos]

def rawProxySignedBit (b : Bool) : ℝ := if b then 1 else -1

theorem raw_proxy_right_derivative_signed_bit {f : ℝ→ℝ} {v t : ℝ}
    (hf : HasDerivWithinAt f v (Ici t) t) :
    ∃ b, 0≤rawProxySignedBit b*f t ∧
      HasDerivWithinAt (fun s=>|f s|) (rawProxySignedBit b*v) (Ici t) t := by
  rcases lt_trichotomy (f t) 0 with hm|hz|hp
  · refine ⟨false,?_,?_⟩
    · simp only [rawProxySignedBit,Bool.false_eq_true,ite_false,neg_one_mul]
      exact neg_nonneg.mpr hm.le
    · simpa [rawProxySignedBit] using (hf.hasFDerivWithinAt.abs_of_neg hm).hasDerivWithinAt
  · by_cases hv : 0≤v
    · refine ⟨true,by simp [hz],?_⟩
      simpa only [rawProxySignedBit,ite_true,one_mul,abs_of_nonneg hv] using
        raw_proxy_right_derivative_abs_of_zero hf hz
    · refine ⟨false,by simp [hz],?_⟩
      simpa only [rawProxySignedBit,Bool.false_eq_true,ite_false,neg_one_mul,abs_of_neg (lt_of_not_ge hv)] using
        raw_proxy_right_derivative_abs_of_zero hf hz
  · refine ⟨true,by simpa [rawProxySignedBit] using hp.le,?_⟩
    simpa [rawProxySignedBit] using (hf.hasFDerivWithinAt.abs_of_pos hp).hasDerivWithinAt

#print axioms raw_proxy_right_derivative_signed_bit
end
end JSP960.TrueFourCycle

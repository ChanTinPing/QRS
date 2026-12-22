module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterClampedRegular
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedJetForms
public import BookPrivateCavitySameMStaticTrueDegreeGateNativeFiniteRow
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology ENNReal BigOperators
noncomputable section

theorem degree_gate_small_log_one_sub (y ρ : ℝ) (hρ : 0≤ρ) (hP : ρ≤1/2) (hY : |y|≤ρ) :
    |Real.log (1-y)|≤2*ρ := by
  have hE := abs_le.mp hY
  have hPos : 0<1-y := by linarith [hE.2]
  apply abs_le.mpr
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hPos)
    rw [Real.log_inv] at h
    have hB : (1-y)⁻¹-1≤2*ρ := by
      have hi : (1-y)⁻¹-1=y/(1-y) := by field_simp; ring
      rw [hi,div_le_iff₀ hPos]
      exact hE.2.trans (by nlinarith only [mul_nonneg hρ (show 0≤1-2*y by linarith [hE.2])])
    linarith only [h,hB]
  · have h := Real.log_le_sub_one_of_pos hPos
    linarith only [h,hE.1,hρ]

theorem degree_gate_signed_baseline_exponents {E T : Type} (C : Catalog (E:=E) (T:=T))
    (Z : E→DegreeGateParameterJet) (Y : E→T→DegreeGateParameterJet)
    (e : E) (q : T) (a η ρ : ℝ) (hρ : 0≤ρ) (hη : 0≤η) (hSmall : 2*η+6*ρ≤1/2)
    (hZ : ∀ i,|(Z i).v a|≤η) (hY : ∀ i∈[e,C.left e q,C.right e q],|(Y i q).v a|≤ρ) :
    let XF := (C.degreeGateParameterFaceExponent Z Y e q).v a
    let XB := (C.degreeGateParameterBranchExponent Z Y e q).v a
    |Real.exp XF|≤2 ∧ |Real.exp XF-1|≤(4*η+12*ρ) ∧
      |Real.exp XB|≤2 ∧ |Real.exp XB-1|≤(4*η+8*ρ) := by
  intro XF XB
  have hρ' : ρ≤1/2 := by linarith
  have hLog (i : E) (hi : i∈[e,C.left e q,C.right e q]) :
      |Real.log (1-(Y i q).v a)|≤2*ρ := degree_gate_small_log_one_sub _ _ hρ hρ' (hY i hi)
  have hB : |XB|≤2*η+4*ρ := by
    change |(Z (C.left e q)).v a+(Z (C.right e q)).v a-
      (Real.log (1-(Y (C.left e q) q).v a)+Real.log (1-(Y (C.right e q) q).v a))|≤_
    have hz : |(Z (C.left e q)).v a+(Z (C.right e q)).v a|≤η+η :=
      (abs_add_le _ _).trans (add_le_add (hZ _) (hZ _))
    have hl : |Real.log (1-(Y (C.left e q) q).v a)+Real.log (1-(Y (C.right e q) q).v a)|≤2*ρ+2*ρ :=
      (abs_add_le _ _).trans (add_le_add (hLog _ (by simp)) (hLog _ (by simp)))
    exact ((abs_sub _ _).trans (add_le_add hz hl)).trans_eq (by ring)
  have hF : |XF|≤2*η+6*ρ := by
    change |XB-Real.log (1-(Y e q).v a)|≤_
    exact ((abs_sub _ _).trans (add_le_add hB (hLog _ (by simp)))).trans_eq (by ring)
  have hEb := (Real.abs_exp_sub_one_le (hB.trans (by linarith))).trans (mul_le_mul_of_nonneg_left hB (by norm_num))
  have hEf := (Real.abs_exp_sub_one_le (hF.trans (by linarith))).trans (mul_le_mul_of_nonneg_left hF (by norm_num))
  refine ⟨?_,hEf.trans_eq (by ring),?_,hEb.trans_eq (by ring)⟩
  · have h := (abs_add_le (Real.exp XF-1) (1:ℝ)).trans (add_le_add hEf (show |(1:ℝ)|≤1 by norm_num))
    rw [sub_add_cancel] at h
    exact h.trans (by linarith)
  · have h := (abs_add_le (Real.exp XB-1) (1:ℝ)).trans (add_le_add hEb (show |(1:ℝ)|≤1 by norm_num))
    rw [sub_add_cancel] at h
    exact h.trans (by linarith)

end
end JSP960.BookPrivateCavity

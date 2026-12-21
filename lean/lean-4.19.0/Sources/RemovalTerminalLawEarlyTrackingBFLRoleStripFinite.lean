module

public import RemovalTerminalLawEarlyTrackingBFLRoleLadderScale
public import RemovalTerminalLawEarlyTrackingBFLRoleInterior
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

theorem bflRole_terminal_edge_count (s t : LadderState) (hs : LadderGood s)
    (c : LadderLetter) (hr : ladderStep s c=some t) :
    (t.edges \ s.edges).card=c.edgeCount ∧ 1≤(t.edges \ s.edges).card ∧
      (t.edges \ s.edges).card≤2 := by
  have hmono := ladderStep_edges_mono s t c hr
  have hC := (ladderStep_good_count s t c hs hr).2.2
  rw [Finset.card_sdiff_of_subset hmono,hC,Nat.add_sub_cancel_left]
  cases c <;> decide

/-- Actual two-child frontier budget. The signed lower bound includes both
the usual one-third child and favorable same-variable feedback. -/
theorem bflRole_strip_drift_bound {ι : Type*} (P : Finset ι) (hP : P.card≤2)
    (F : ι→ℝ) (Δ rate e X Q B σ err η : ℝ)
    (hσ : |σ|=1) (hQ : 0<Q) (he : 0<e) (hr : 0≤rate) (hB : 0≤B) (hη : 0≤η)
    (hX : (1-1/(4*e))*B≤σ*X)
    (hF : ∀ j∈P, -(1+η)*rate*B*Q/3≤σ*F j)
    (hMean : |Δ+rate*e*X+(∑ j∈P,F j)/Q|≤err) :
    σ*Δ+rate*(e-1)*B ≤ rate*B*(-1/12+(2*η)/3)+err := by
  have hF' : -(1+η)*rate*B*Q*(2/3)≤σ*(∑ j∈P,F j) := by
    rw [Finset.mul_sum]
    have hC : (P.card:ℝ)≤2 := by exact_mod_cast hP
    have hN : -(1+η)*rate*B*Q/3≤0 := by
      have h := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0≤1+η) hr) hB) hQ.le
      linarith only [h]
    have H := Finset.sum_le_sum hF
    rw [Finset.sum_const,nsmul_eq_mul] at H
    have H' := mul_le_mul_of_nonpos_right hC hN
    linarith only [H,H']
  have hS : σ*(Δ+rate*e*X+(∑ j∈P,F j)/Q)≤err := by
    apply (le_abs_self _).trans
    rwa [abs_mul,hσ,one_mul]
  have hX' : (e-1/4)*B≤e*(σ*X) := by
    convert mul_le_mul_of_nonneg_left hX he.le using 1
    field_simp [he.ne']

  have hF'' : -(1+η)*rate*B*(2/3)≤(σ*(∑ j∈P,F j))/Q := by
    rw [le_div_iff₀ hQ]
    nlinarith only [hF']
  simp only [div_eq_mul_inv,mul_assoc] at hS hF''
  nlinarith only [hS,hF'',mul_le_mul_of_nonneg_left hX' hr]

/-- Converting the actual unnormalised signed drift into the moving score
only needs the current upper strip. -/
theorem bflRole_normalized_strip_nonpositive
    (X Δ B B' σ : ℝ) (hB : 0<B) (hB' : 0<B') (hMon : B'≤B)
    (hX : σ*X≤B) (hD : σ*Δ+(B-B')≤0) :
    σ*(X+Δ)/B'-σ*X/B≤0 := by
  have h := mul_le_mul_of_nonneg_right hX (sub_nonneg.mpr hMon)
  apply sub_nonpos.mpr
  rw [div_le_div_iff₀ hB' hB]
  nlinarith only [h,mul_le_mul_of_nonneg_right hD hB.le]

end JSP960.RemovalTerminalLaw

module

public import TrueFourCycleEffectiveSignedPrefixLeftFactor
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

theorem effective_physical_signed_right_prefix_closing {N Δ : ℕ}
    (g : Graph) (os : Finset Offer) (hw : ∀ a∈os,Eligible g a)
    (hPool : ∀ a,Eligible g a→a∈os) (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (hBounds : ∀ e∈g.toFinset,e.2<N) (hΔ : ∀ e∈g.toFinset,(edgeHitChoices os e).card≤Δ)
    (D : ℝ) (hD : 0<D) (u : GraphVertex g)
    (F : ℝ→EffectiveEucEnd (effectivePhysicalSpoke g u)) (hF : Continuous F)
    {C : ℝ} (hC : 0≤C) (hFb : ∀ t, ‖F t‖≤C) (k : ℕ)
    {S a b c P Q : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤S)
    (hc : 0≤c) (hP0 : 0≤P) (hQ0 : 0≤Q)
    (H : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
    (hFlat : ∀ ts : List ℝ, ts.length=k+1 → ∀ i j,
       |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod i j|≤
          c*(Fintype.card (effectivePhysicalSpoke g u):ℝ)⁻¹)
    (hP : ∀ t∈Icc a b,∀ j,rowAbs (effectiveOperatorMatrix (effectiveOrderedEvolution true a F t)) j≤P)
    (hQ : ∀ j,rowAbs H j≤Q) :
    let E := effectiveOrderedEvolution true a F
    let R := effectiveOperatorMatrix (E b -
      ∑ l ∈ Finset.range (k+1), orderedLinkDyson true a F (fun _=>E a) l b)
    (∑ i,∑ j,(D*effectivePhysicalLink g u D i j) * |(H*R) i j|) ≤
      (Δ:ℝ)*c*((b-a)^(k+1)/((k+1).factorial:ℝ))*P*Q := by
  letI := effective_physical_spoke_nonempty g u
  let m : ℝ := Fintype.card (effectivePhysicalSpoke g u)
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  let mask := fun i j=>D*effectivePhysicalLink g u D i j
  have hMask (i j) : 0 ≤ mask i j := mul_nonneg hD.le (effective_physical_link_nonneg g u hD.le i j)
  have hRows := (effective_physical_link_rows g os hw hPool hSort hBounds hΔ D hD.le u).1
  have hWeight (i) : ∑ j,mask i j ≤ (Δ:ℝ) := by
    unfold mask
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hRows i) hD.le).trans_eq
      (by rw [←mul_assoc,mul_comm D (Δ:ℝ),mul_assoc,mul_inv_cancel₀ hD.ne',mul_one])
  have hSum : ∑ i,∑ j,mask i j ≤ m *(Δ:ℝ) :=
    by simpa [m] using sum_le_sum (s:=univ) (fun i _=>hWeight i)
  have h := effective_signed_prefix_with_left_factor F hF hC hFb k ha hab hb
      (mul_nonneg hc (inv_nonneg.mpr hm.le)) hP0 mask H hMask hFlat hP hQ
  refine h.trans ?_
  let v := (b-a)^(k+1)/((k+1).factorial:ℝ)
  have hv : 0 ≤ v := by unfold v; exact div_nonneg (pow_nonneg (sub_nonneg.mpr hab) _) (by positivity)
  have hz : 0 ≤ c *m⁻¹*(v*P) := mul_nonneg (mul_nonneg hc (inv_nonneg.mpr hm.le)) (mul_nonneg hv hP0)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSum hz) hQ0).trans_eq (by
    change m * (Δ:ℝ) * (c*m⁻¹*(v*P)) * Q = (Δ:ℝ)*c*v*P*Q
    field_simp [hm.ne']; ring)

#print axioms effective_physical_signed_right_prefix_closing
end
end JSP960.TrueFourCycle


module

public import TrueFourCycleIndependentOffShortRawConeTyped
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal
noncomputable section

/-- The per-cell price of the actual first debt, with the original
typed clean-atom calibration. The only quantitative inputs are the
actual row/hit bounds at the residual depth. -/
theorem off_short_actual_ordered_cell_calibration
    (N d q k B L J a b : ℕ) (G : Graph) (base τ₀ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (dial : ℝ≥0∞) [Fact (dial≤1)] (h δ ρ η : ℝ)
    (hh : 0<h) (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2) (hρ : 0≤ρ)
    (hDL : q+(k+1+a)+1≤d) (hDR : q+(k+1+b)+1≤d)
    (hη : Real.exp (2*((1+2*(k+1+a+b):ℕ):ℝ)*δ)-1+2*ρ≤η) (hη₁ : η≤1) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ b∈T,Eligible G b := fun _ hb=>(mem_filter.mp hb).2
    let K := degreeGateEdgeCatalog T
    let C := physicalCatalog G T hw
    (∀ (τ : CutFace T), ∀ j≥q,∀ (e : CutEdge G) (Z : Finset Offer),
      Z.card≤3→∀ s∈Set.Icc (0:ℝ) 1,
      |(∏ b∈(K.offers e.1)\Z,
        (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 dial) j e.1 b s).toReal))-
        degreeGateModelQ h s|≤δ*degreeGateModelQ h s) →
    (∀ (τ : CutFace T), ∀ j≥q,∀ (e : CutEdge G) (b : CutFace T),b∈C.offers e→
      ∀ s∈Set.Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 dial) j e.1 b.1 s).toReal≤ρ) →
    let A := offShortActualOrderedLengthCell N d k B L J a b G base τ₀ e hSort
    |(∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z)-
      (∑ z∈A,offShortActualNativeLeadingWeight h k z)|≤
        (A.card:ℝ)*(η*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1)) := by
  intro T hw K C hRow hHit A
  let M := degreeGateModelQ h 1 * degreeGateForkMass h a b (k+1) 1
  have hQ : 0≤degreeGateModelQ h 1 := by unfold degreeGateModelQ; positivity
  have hM : 0≤M := mul_nonneg hQ (degree_gate_fork_mass_pos h hh a b (k+1))
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z∈A,|degreeGateNativeMarkedCoefficient N d G 1 dial.toReal z -
        offShortActualNativeLeadingWeight h k z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z∈A,η*M := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hz',hZero,hNN⟩ := off_short_actual_ordered_relative_atoms N d k B L J a b G
        base τ₀ e hSort he z hz
      let P := offNativeSelectedMarkLift N d (k+1+a) (k+1+b) (k+1) G base z hz'
      let S := degreeGateLayers T (degreeGateCoverStart z.1.1 z.1.2 base) d
      let hs := degree_gate_tree_layers T _ (degree_gate_tree_start z.1.1 z.1.2 base) d
      have hFork : offNativeNested S hs P.t P.u P.ht P.hu=false := by
        apply off_short_raw_nonnested_implies_typed
        rw [P.addrLeft,P.addrRight]
        exact hNN
      have hClean := off_native_canonical_injective_raw_atom N d (k+1+a) (k+1+b) (k+1)
        G base z hz' hZero hFork
      have hLen : (k+1+a)+((k+1+b)-(k+1))=k+1+a+b := by omega
      have hb : (k+1+b)-(k+1)=b := by omega
      have ha : (k+1+a)-(k+1)=a := by omega
      have hSmall : Real.exp (2*((1+2*((k+1+a)+((k+1+b)-(k+1))):ℕ):ℝ)*δ)-1+2*ρ≤1 := by
        rw [hLen]
        exact hη.trans hη₁
      have h := off_native_atom_clean_cell_relative N d q (k+1+a) (k+1+b) (k+1) G
        dial h δ ρ hh hδ₀ hδ₁ hρ hDL hDR hRow hHit hSmall z hz' hClean
      obtain ⟨_,hW,hV⟩ := Finset.mem_filter.mp hz
      unfold offShortActualNativeLeadingWeight
      rw [hW,hV,ha,hb]
      rw [hLen, ha, hb] at h
      have hPaid := h.trans (mul_le_mul_of_nonneg_right hη hM)
      simpa only [hLen,ha,hb,M,mul_assoc] using hPaid
    _ = _ := by simp [M]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedInducedBudget
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedPhaseRawRestore
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCommonRawFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- A common physical path matrix with separately signed interior
two-clock/one-clock, boundary, and independent-overlap pieces. The
two independent copies in the last sector are not interpreted as
a signed native operator. -/
theorem effective_proxy_signed_common_matrix_budget
    {g : Graph} {D u : ℝ} (hD : 0<D)
    (E A B L R I : ∀ v : GraphVertex g,
      Matrix (effectivePhysicalSpoke g v) (effectivePhysicalSpoke g v) ℝ)
    (hEq : ∀ v x y,E v x y=A v x y+B v x y+L v x y+R v x y-I v x y)
    {a b c d e : ℝ}
    (hA : (∑ v : GraphVertex g,effectiveOccupiedAbs (fun x y=>D*effectivePhysicalLink g v D x y) (A v))≤a*D*Real.exp (-u))
    (hB : (∑ v : GraphVertex g,effectiveOccupiedAbs (fun x y=>D*effectivePhysicalLink g v D x y) (B v))≤b*D*Real.exp (-u))
    (hL : (∑ v : GraphVertex g,effectiveOccupiedAbs (fun x y=>D*effectivePhysicalLink g v D x y) (L v))≤c*D*Real.exp (-u))
    (hR : (∑ v : GraphVertex g,effectiveOccupiedAbs (fun x y=>D*effectivePhysicalLink g v D x y) (R v))≤d*D*Real.exp (-u))
    (hI : (∑ v : GraphVertex g,effectiveOccupiedAbs (fun x y=>D*effectivePhysicalLink g v D x y) (I v))≤e*D*Real.exp (-u)) :
    (∑ v : GraphVertex g,effectiveOccupiedAbs (fun x y=>D*effectivePhysicalLink g v D x y) (E v))≤
      (a+b+c+d+e)*D*Real.exp (-u) := by
  classical
  let W (F : ∀ v : GraphVertex g,Matrix (effectivePhysicalSpoke g v) (effectivePhysicalSpoke g v) ℝ)
      (v : GraphVertex g) := effectiveOccupiedAbs (fun x y=>D*effectivePhysicalLink g v D x y) (F v)
  have hPt (v : GraphVertex g) : W E v≤W A v+W B v+W L v+W R v+W I v := by
    unfold W effectiveOccupiedAbs
    simp only [←sum_add_distrib]
    refine sum_le_sum fun x _=>sum_le_sum fun y _=>?_
    rw [hEq]
    have h := (abs_sub (A v x y+B v x y+L v x y+R v x y) (I v x y)).trans
      (add_le_add_right
        ((abs_add_le _ _).trans (add_le_add_right
          ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)) _)
    exact (mul_le_mul_of_nonneg_left h
      (mul_nonneg hD.le (effective_physical_link_nonneg g v hD.le x y))).trans_eq (by ring)
  calc
    _ ≤ ∑ v,(W A v+W B v+W L v+W R v+W I v) := sum_le_sum fun v _=>hPt v
    _ ≤ a*D*Real.exp (-u)+b*D*Real.exp (-u)+c*D*Real.exp (-u)+d*D*Real.exp (-u)+e*D*Real.exp (-u) := by
      simp only [sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add (add_le_add hA hB) hL) hR) hI
    _ = _ := by ring

/-- Exact same-host induced word decomposition across all retained
lengths. All five matrices use the same positions, laws and physical
endpoints; only the finite signed sector per word is different. -/
theorem effective_proxy_signed_induced_matrix_decompose
    {g : Graph} {D : ℝ} (S : Finset ℕ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)] (t : ℝ)
    (v : GraphVertex g) (x y : effectivePhysicalSpoke g v) :
    let P (L : ℕ) := EffectiveProxyOccupiedWordFibre (D:=D) (L-2) v x y hSort
    let μ (L : ℕ) := fun _ : Fin (L-2+2)=>clockMeasure
    let ν (L : ℕ) (w : P L) := effectiveLabelPathLifetimes w.val
      (fun e=>law e.val) (effectiveProxyFullRimLaw g v law)
    let A (L : ℕ) (w : P L) := effectiveProxySignedSpokePiece (μ L) (ν L w) t t
    let B (L : ℕ) (w : P L) := effectiveProxySignedFacePiece (μ L) (ν L w) t t
    (∑ L∈S,∑ w : P L,effectiveProxyPathCovariance (μ L) (ν L w) t t) =
      (∑ L∈S,∑ w : P L,∑ j : Fin (L-2+1),A L w ⟨j.val+1,by have := j.isLt;omega⟩)+
      (∑ L∈S,∑ w : P L,∑ j,B L w j)+
      (∑ L∈S,∑ w : P L,A L w 0)+
      (∑ L∈S,∑ w : P L,A L w (Fin.last (L-2+2)))-
      (∑ L∈S,∑ w : P L,effectiveProxySignedIndepOverlap (μ L) (ν L w) t t) := by
  classical
  intro P μ ν A B
  simp only [←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun L _=>sum_congr rfl fun w _=>?_
  have h := effective_proxy_signed_covariance_pieces
    (show 0<L-2+2 by omega) (μ L) (ν L w) t t
  change effectiveProxyPathCovariance (μ L) (ν L w) t t =
    ((A L w 0+A L w (Fin.last (L-2+2)))+
      (∑ j : Fin (L-2+1),A L w ⟨j.val+1,by have := j.isLt;omega⟩)+
      (∑ j,B L w j))-effectiveProxySignedIndepOverlap (μ L) (ν L w) t t at h
  rw [h]
  abel

#print axioms effective_proxy_signed_common_matrix_budget
#print axioms effective_proxy_signed_induced_matrix_decompose
end
end JSP960.TrueFourCycle

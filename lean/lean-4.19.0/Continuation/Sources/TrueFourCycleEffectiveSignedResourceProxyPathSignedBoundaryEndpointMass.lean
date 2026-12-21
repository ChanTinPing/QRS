module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualBoundaryPhase
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedBoundaryFiniteEntry
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedBoundaryAbsolute
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Restore the two endpoint survival factors and use the symmetry of the bare
occupied mask only. This is an actual common-field boundary calculation:
the letter, the tail, and the horizon coincide with the native phase matrix. -/
theorem effective_proxy_signed_physical_boundary_mass
    (g : Graph) {D S U R : ℝ} (hD : 0 < D) (hU : U∈Icc 0 S)
    (law : CutEdge g → Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hLaw : ∀ e,Continuous (offLifetimeTail (law e)))
    (θ : CutEdge g → ℝ → ℝ)
    (hPhys : ∀ z∈Icc 0 S,effectiveLinkPhysicalTime D z∈Icc (0:ℝ) 1)
    (hTail : ∀ e z,z∈Icc 0 S → offLifetimeTail (law e) (effectiveLinkPhysicalTime D z) =
      Real.exp (-z)*θ e z)
    (hPos : ∀ e z,z∈Icc 0 S → 0 < offLifetimeTail (law e) (effectiveLinkPhysicalTime D z))
    (hUpper : ∀ e,offLifetimeTail (law e) (effectiveLinkPhysicalTime D U) ≤ 2*Real.exp (-U))
    (J : Finset ℕ)
    (hB : ∀ v p,p∈J → ∀ x y,0 ≤ effectiveProxyActualBoundaryPhaseTerm g v D U θ law p x y) :
    let t := effectiveLinkPhysicalTime D U
    let I (v : GraphVertex g) := effectivePhysicalSpoke g v
    let m (v : GraphVertex g) := fun x : I v => law x.val
    let r (v : GraphVertex g) := effectiveProxyFullRimLaw g v law
    let M (v : GraphVertex g) := fun x y => D*effectivePhysicalLink g v D x y
    let P (v : GraphVertex g) (p : ℕ) (x y : I v) :=
      {w : Fin (p+2) → I v // w 0=x ∧ w (Fin.last (p+1))=y}
    let F (v : GraphVertex g) (x y : I v) :=
      ∑ p∈J,∑ w : P v p x y,effectiveProxySignedSpokePiece (fun _ : Fin (p+1) => clockMeasure)
        (effectiveLabelPathLifetimes w.val (m v) (r v)) t t (Fin.last (p+1))
    let G (v : GraphVertex g) (x y : I v) :=
      ∑ p∈J,∑ w : P v p x y,effectiveProxySignedSpokePiece (fun _ : Fin (p+1) => clockMeasure)
        (effectiveLabelPathLifetimes w.val (m v) (r v)) t t 0
    (∑ v,effectiveOccupiedAbs (M v)
      (∑ p∈J,effectiveProxyActualBoundaryPhaseTerm g v D U θ law p)) ≤ R*D*Real.exp U →
    (∑ v,effectiveOccupiedAbs (M v) (G v+F v)) ≤ 8*R*D*Real.exp (-U) := by
  classical
  intro t I m r M P F G hPhase
  let Q := Real.exp (-U)
  let B (v : GraphVertex g) := effectiveProxyActualBoundaryPhaseTerm g v D U θ law
  let c (v : GraphVertex g) := effectiveOccupiedAbs (M v) (∑ p∈J,B v p)
  have hV (v : GraphVertex g) :
      effectiveOccupiedAbs (M v) (G v+F v) ≤ (8*(c v/(D*Real.exp U)))*D*Q := by
    have hM : ∀ x y,0 ≤ M v x y := fun x y =>
      mul_nonneg hD.le (effective_physical_link_nonneg g v hD.le x y)
    have hSym : ∀ x y,M v x y=M v y x := fun x y =>
      congrArg (fun z=>D*z) (effective_physical_link_symmetric g v D x y)
    have hNorm : c v ≤ (c v/(D*Real.exp U))*D*Real.exp U := by
      apply le_of_eq
      symm
      calc
        _ = (c v/(D*Real.exp U))*(D*Real.exp U) := by ring
        _ = c v := div_mul_cancel₀ _ (mul_ne_zero hD.ne' (Real.exp_ne_zero _))
    have H := effective_proxy_signed_boundary_absolute (M v) hM hSym J (B v) (hB v)
      hD.le (fun x : I v=>offLifetimeTail (m v x) t)
      (fun x=>⟨(hPos x.val U hU).le,hUpper x.val⟩) hNorm
    have hF : F v = fun x y =>
        (offLifetimeTail (m v x) t*offLifetimeTail (m v y) t)*
          (∑ p∈J,(-1:ℝ)^(p+1)*B v p x y) := by
      funext x y
      exact (effective_proxy_signed_boundary_finite_entry g v hD hU law hLaw θ
        hPhys hTail hPos J x y).1
    have hG : G v = fun x y =>
        (offLifetimeTail (m v x) t*offLifetimeTail (m v y) t)*
          (∑ p∈J,(-1:ℝ)^(p+1)*B v p y x) := by
      funext x y
      exact (effective_proxy_signed_boundary_finite_entry g v hD hU law hLaw θ
        hPhys hTail hPos J x y).2
    rw [hF,hG,add_comm]
    exact H
  have hE : Real.exp U*Q=1 := by unfold Q; rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hScale (v : GraphVertex g) :
      (8*(c v/(D*Real.exp U)))*D*Q = 8*Q^2*c v := by
    field_simp [hD.ne',Real.exp_ne_zero]
    calc
      _ = (8*D*Q*c v)*(Real.exp U*Q) := by rw [hE]; ring
      _ = _ := by ring
  calc
    _ ≤ ∑ v,8*Q^2*c v := sum_le_sum fun v _=>(hV v).trans_eq (hScale v)
    _ = 8*Q^2*(∑ v,c v) := (mul_sum _ _ _).symm
    _ ≤ 8*Q^2*(R*D*Real.exp U) := mul_le_mul_of_nonneg_left hPhase (by positivity)
    _ = _ := by
      change 8*Q^2*(R*D*Real.exp U)=8*R*D*Q
      calc
        _ = (8*R*D*Q)*(Real.exp U*Q) := by ring
        _ = _ := by rw [hE,mul_one]

#print axioms effective_proxy_signed_physical_boundary_mass
end
end JSP960.TrueFourCycle

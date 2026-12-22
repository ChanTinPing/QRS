module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCommonTotalNorm
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSelectedPhysicalWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- The one canonical occupied covariance is exactly the one to be passed
to the proxy's signed raw slot comparison. This conditional finite lemma
has no cutoff or asymptotic implicit in its five bills. -/
theorem effective_proxy_signed_physical_common_five_bills
    {g : Graph} {D t : ℝ} (hD : 0<D)
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (S : Finset ℕ) (d₀ d₁ d₂ : ℕ)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (a c bR bC : ℕ→ℝ) (bU : ℝ) :
    let I (v : GraphVertex g) := effectivePhysicalSpoke g v
    let M (v : GraphVertex g) := fun x y=>D*effectivePhysicalLink g v D x y
    let P (v : GraphVertex g) (L : ℕ) (x y : I v) :=
      {w : Fin (L-2+3)→I v // w 0=x ∧ w (Fin.last (L-2+2))=y}
    let O (v : GraphVertex g) (L : ℕ) (x y : I v) :=
      EffectiveProxyOccupiedWordFibre (D:=D) (L-2) v x y hSort
    let μ (L : ℕ) := fun _ : Fin (L-2+2)=>clockMeasure
    let ν (v : GraphVertex g) (L : ℕ) (w : Fin (L-2+3)→I v) :=
      effectiveLabelPathLifetimes w (fun x=>law x.val) (effectiveProxyFullRimLaw g v law)
    let A (L : ℕ) (v : GraphVertex g) (x y : I v) :=
      ∑ w : O v L x y,effectiveProxySignedWordCut true d₀ d₁ d₂ (μ L) (ν v L w.val) t t
    let C (L : ℕ) (v : GraphVertex g) (x y : I v) :=
      ∑ w : O v L x y,effectiveProxySignedIndepOverlap (μ L) (ν v L w.val) t t
    let H (L : ℕ) (v : GraphVertex g) (w : Fin (L-2+3)→I v) :=
      effectiveProxySignedWordCut false d₀ d₁ d₂ (μ L) (ν v L w) t t
    let F (v : GraphVertex g) (x y : I v) :=
      ∑ L∈S,∑ w : O v L x y,effectiveProxyPathCovariance (μ L) (ν v L w.val) t t
    let U (v : GraphVertex g) (x y : I v) :=
      ∑ L∈S,∑ w : P v L x y,H L v w.val
    let Rep (L : ℕ) (v : GraphVertex g) :=
      ∑ x : I v,∑ y : I v,M v y x*
        (∑ w : P v L x y,if ¬Function.Injective w.val then |H L v w.val| else 0)
    let Chord (L : ℕ) (v : GraphVertex g) :=
      ∑ x : I v,∑ y : I v,M v y x*
        (∑ w : P v L x y,if Function.Injective w.val ∧ ¬effectiveProxyWordInduced v hSort w.val
          then |H L v w.val| else 0)
    (∀ L∈S,∀ v w,(∃ j : Fin (L-2+2),
      effectivePhysicalLink g v D (w j.castSucc) (w j.succ)=0)→H L v w=0) →
    (∑ v,effectiveOccupiedAbs (M v) (U v))≤bU →
    (∀ L∈S,(∑ v,effectiveOccupiedAbs (M v) (A L v))≤a L) →
    (∀ L∈S,(∑ v,effectiveOccupiedAbs (M v) (C L v))≤c L) →
    (∀ L∈S,(∑ v,Rep L v)≤bR L) →
    (∀ L∈S,(∑ v,Chord L v)≤bC L) →
    (∑ v,effectiveOccupiedAbs (M v) (F v))≤
      bU+(∑ L∈S,a L)+(∑ L∈S,c L)+(∑ L∈S,bR L)+(∑ L∈S,bC L) := by
  classical
  intro I M P O μ ν A C H F U Rep Chord hZero hU hA hC hR hC'
  let G (v : GraphVertex g) (x y : I v) := ∑ L∈S,∑ w : O v L x y,H L v w.val
  have hSplit :
      (∑ v,effectiveOccupiedAbs (M v) (F v))≤
        (∑ v,effectiveOccupiedAbs (M v) (∑ L∈S,A L v))+
        (∑ v,effectiveOccupiedAbs (M v) (G v))+
        (∑ v,effectiveOccupiedAbs (M v) (∑ L∈S,C L v)) := by
    have hASum (v : GraphVertex g) :
        (∑ L∈S, A L v : Matrix (I v) (I v) ℝ) =
          fun i j => ∑ L∈S, A L v i j := by
      ext i j
      exact Matrix.sum_apply i j S _
    have hCSum (v : GraphVertex g) :
        (∑ L∈S, C L v : Matrix (I v) (I v) ℝ) =
          fun i j => ∑ L∈S, C L v i j := by
      ext i j
      exact Matrix.sum_apply i j S _
    simp_rw [hASum,hCSum]
    simpa only [M,O,μ,ν,A,C,H,F,G,effectiveOccupiedAbs] using
      effective_proxy_signed_short_long_independent_norm (t := t) hD hSort S d₀ d₁ d₂ law
  exact effective_proxy_signed_common_total_norm I S M F G U A C Rep Chord a c bR bC bU
    (fun v x y=>mul_nonneg hD.le (effective_physical_link_nonneg g v hD.le x y)) hSplit
    (fun v=>effective_proxy_signed_whole_induced_correction v hD hSort S
      (fun L=>H L v) (fun L hL=>hZero L hL v)) hU hA hC hR hC'

#print axioms effective_proxy_signed_physical_common_five_bills
end
end JSP960.TrueFourCycle

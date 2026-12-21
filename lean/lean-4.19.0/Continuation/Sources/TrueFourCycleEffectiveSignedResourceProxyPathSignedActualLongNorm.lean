module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualLongCast
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedNativeLongNorm
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- Four exact physical fields with identical endpoints and the same retained
calendar. The triangle inequality is applied once to the two summed interior
fields and the paired boundary, not separately to lengths or traversals. -/
theorem effective_proxy_signed_actual_long_norm_of_sectors {V : Type*} [Fintype V]
    (I : V → Type*) [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
    (M : ∀ v,Matrix (I v) (I v) ℝ) (hM : ∀ v x y,0 ≤ M v x y)
    (m : ∀ v,I v → Measure ℝ) (r : ∀ v,I v → I v → Measure ℝ) (t s : ℝ)
    {n K d₀ d₁ d₂ : ℕ}
    (hS : effectiveProxyMixedRetainedLengths n = Finset.Icc 3 K)
    (hd₀ : 3 ≤ d₀) (hd₁ : 3 ≤ d₁) {X Y : ℝ} :
    let S := effectiveProxyMixedRetainedLengths n
    let I₀ := effectiveProxyTotalLengthPairs K 2 \ (range d₀ ×ˢ range d₀)
    let I₁ := effectiveProxyTotalLengthPairs K 1 \ (range d₁ ×ˢ range d₁)
    let J := effectiveProxySignedBoundaryLengths S d₂
    let P (v : V) (L : ℕ) (x y : I v) :=
      {w : Fin (L+1) → I v // w 0 = x ∧ w (Fin.last L) = y}
    let A (v : V) (x y : I v) :=
      ∑ p∈I₀,effectiveProxySignedPhysicalSpokePair (m v) (r v) t s x y p.1 p.2
    let B (v : V) (x y : I v) :=
      ∑ p∈I₁,effectiveProxySignedPhysicalFacePair (m v) (r v) t s x y p.1 p.2
    let C (v : V) (x y : I v) :=
      ∑ p∈J,∑ w : P v (p+1) x y,effectiveProxySignedSpokePiece
        (fun _ : Fin (p+1) => clockMeasure)
        (effectiveLabelPathLifetimes w.val (m v) (r v)) t s 0
    let E (v : V) (x y : I v) :=
      ∑ p∈J,∑ w : P v (p+1) x y,effectiveProxySignedSpokePiece
        (fun _ : Fin (p+1) => clockMeasure)
        (effectiveLabelPathLifetimes w.val (m v) (r v)) t s (Fin.last (p+1))
    let F (v : V) (x y : I v) :=
      ∑ L∈S,∑ w : {w : Fin (L-2+3) → I v // w 0 = x ∧ w (Fin.last (L-2+2)) = y},
        effectiveProxySignedWordCut false d₀ d₁ d₂
          (fun _ : Fin (L-2+2) => clockMeasure)
          (effectiveLabelPathLifetimes w.val (m v) (r v)) t s
    (∑ v,(effectiveOccupiedAbs (M v) (A v)+effectiveOccupiedAbs (M v) (B v))) ≤ X →
    (∑ v,effectiveOccupiedAbs (M v) (C v+E v)) ≤ Y →
    (∑ v,effectiveOccupiedAbs (M v) (F v)) ≤ X+Y := by
  classical
  intro S I₀ I₁ J P A B C E F hI hE
  apply effective_proxy_signed_native_long_norm I M F A B C E hM ?_ hI hE
  intro v x y
  have hCast : F v x y = ∑ L∈S,∑ w : P v L x y,
      effectiveProxySignedWordCut false d₀ d₁ d₂
        (fun _ : Fin L => clockMeasure)
        (effectiveLabelPathLifetimes w.val (m v) (r v)) t s := by
    apply sum_congr rfl
    intro L hL
    have hMem : L ∈ effectiveProxyMixedRetainedLengths n := hL
    rw [hS] at hMem
    exact effective_proxy_signed_actual_long_length_cast (m v) (r v) t s x y d₀ d₁ d₂
      ((by decide : 2 ≤ 3).trans (Finset.mem_Icc.mp hMem).1)
  exact hCast.trans (effective_proxy_signed_native_long_four_reindex
    (m v) (r v) t s x y (d₂:=d₂) hS hd₀ hd₁)

#print axioms effective_proxy_signed_actual_long_norm_of_sectors
end
end JSP960.TrueFourCycle

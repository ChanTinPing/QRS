module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkClosedLink
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

def offNativeRootForkTriangle (J : ℕ) : Finset (ℕ×ℕ) :=
  ((range (J+1)) ×ˢ (range (J+1))).filter fun w=>w.1+w.2≤J

def offNativeRootForkLongLengths (J L : ℕ) : Finset (ℕ×ℕ) :=
  (offNativeRootForkTriangle J).filter fun w=>L<w.1∨L<w.2

def offNativeSignedArm (s : ℝ) (a : ℕ) : ℝ := (-s)^a/(a.factorial:ℝ)

def offNativeSignedShortArmPoly (L : ℕ) (s : ℝ) : ℝ :=
  ∑ a∈range (L+1),offNativeSignedArm s a

/-- Keep the native rectangle rather than a total-length short
mask. There is exactly one short square to subtract. -/
theorem off_native_root_signed_rectangle_exact (J L : ℕ) (hJ : 2*L≤J) (s : ℝ) :
    (∑ w∈offNativeRootForkLongLengths J L,offNativeSignedArm s w.1*offNativeSignedArm s w.2)=
      (∑ w∈offNativeRootForkTriangle J,offNativeSignedArm s w.1*offNativeSignedArm s w.2)-
        (offNativeSignedShortArmPoly L s)^2 := by
  classical
  let A := (range (L+1)) ×ˢ (range (L+1))
  let B := offNativeRootForkLongLengths J L
  have hD : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨ha,hb⟩ := mem_product.mp hw
    obtain ⟨_,h⟩ := mem_filter.mp hw'
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    exact h.elim (fun h=>by omega) (fun h=>by omega)
  have hE : A∪B=offNativeRootForkTriangle J := by
    ext w
    constructor
    · intro h
      rcases mem_union.mp h with ha|hb
      · obtain ⟨h₁,h₂⟩ := mem_product.mp ha
        have h₁' := mem_range.mp h₁
        have h₂' := mem_range.mp h₂
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,by omega⟩
      · exact (mem_filter.mp hb).1
    · intro h
      by_cases hh : L<w.1∨L<w.2
      · exact mem_union_right _ (mem_filter.mpr ⟨h,hh⟩)
      · apply mem_union_left
        apply mem_product.mpr
        exact ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  have ha : (∑ w∈A,offNativeSignedArm s w.1*offNativeSignedArm s w.2)=
      (offNativeSignedShortArmPoly L s)^2 := by
    unfold A offNativeSignedShortArmPoly
    rw [Finset.sum_product,pow_two,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
  have H := Finset.sum_union (f:=fun w : ℕ×ℕ=>offNativeSignedArm s w.1*offNativeSignedArm s w.2) hD
  rw [hE,ha] at H
  linarith

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

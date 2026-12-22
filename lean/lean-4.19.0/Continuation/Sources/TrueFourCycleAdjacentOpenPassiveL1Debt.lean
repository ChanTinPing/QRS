module

-- Source-only: the restricted-row L1 fold on the actual native wedge carrier.
public import TrueFourCycleAdjacentPhysicalL1
public import TrueFourCycleAdjacentOpenCompareLedger
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

/-- The only large vertex sums are the two positive target charges,
with the actual fourth-label mask retained. No signed row invariance
or symmetry is assumed. -/
theorem adjacent_open_native_passive_debt_of_target_rows {n : ℕ}
    (g : Graph) (K : AdjacentWedgeKey n→ℝ) (L B E : Fin n→Fin n→ℝ) (M₁ M₂ : ℝ)
    (hL : ∀ x y,|L x y|≤E x y) (hB : ∀ x y,|B x y|≤E x y)
    (h₁ : ∀ c d,(∑ w : AdjacentWedgeKey n,if w.c=c ∧
      d∈openWedgeFourthLabels w.v w.a w.c ∧ nativeAdjacentOpenMask g w d then
      |K w| * E d w.a else 0)≤M₁)
    (h₂ : ∀ a d,(∑ w : AdjacentWedgeKey n,if w.a=a ∧
      d∈openWedgeFourthLabels w.v w.a w.c ∧ nativeAdjacentOpenMask g w d then
      |K w| * E w.c d else 0)≤M₂) :
    (∑ w : AdjacentWedgeKey n,∑ d∈openWedgeFourthLabels w.v w.a w.c,
      if nativeAdjacentOpenMask g w d then |K w*(L w.c d*L d w.a-B w.c d*B d w.a)| else 0)
      ≤(M₁+M₂)*(∑ x,∑ y,|L x y-B x y|) := by
  let Δ (x y : Fin n) := |L x y-B x y|
  let keep (w : AdjacentWedgeKey n) (d : Fin n) :=
    d∈openWedgeFourthLabels w.v w.a w.c ∧ nativeAdjacentOpenMask g w d
  let U (w : AdjacentWedgeKey n) (d : Fin n) := if keep w d then |K w| * E d w.a else 0
  let V (w : AdjacentWedgeKey n) (d : Fin n) := if keep w d then |K w| * E w.c d else 0
  have hPt (w : AdjacentWedgeKey n) (d : Fin n) :
      (if keep w d then |K w*(L w.c d*L d w.a-B w.c d*B d w.a)| else 0)≤
        U w d*Δ w.c d+V w d*Δ d w.a := by
    by_cases h : keep w d
    · rw [ite_eq_left h,abs_mul,show L w.c d*L d w.a-B w.c d*B d w.a =
        (L w.c d-B w.c d)*L d w.a+B w.c d*(L d w.a-B d w.a) by ring]
      have H := abs_add_le ((L w.c d-B w.c d)*L d w.a) (B w.c d*(L d w.a-B d w.a))
      simp only [abs_mul] at H
      refine (mul_le_mul_of_nonneg_left H (abs_nonneg _)).trans ?_
      have a := mul_le_mul_of_nonneg_left (hL d w.a) (abs_nonneg (L w.c d-B w.c d))
      have b := mul_le_mul_of_nonneg_right (hB w.c d) (abs_nonneg (L d w.a-B d w.a))
      refine (mul_le_mul_of_nonneg_left (add_le_add a b) (abs_nonneg _)).trans_eq ?_
      simp only [U,V,Δ,ite_eq_left h]
      ring
    · simp [U,V,h]
  have hSum₁ (d : Fin n) :
      (∑ w : AdjacentWedgeKey n,U w d*Δ w.c d) ≤ ∑ c : Fin n,M₁*Δ c d := by
    have hSel (w : AdjacentWedgeKey n) :
        U w d*Δ w.c d=∑ c : Fin n,if w.c=c then U w d*Δ c d else 0 := by
      rw [Finset.sum_eq_single w.c]
      · simp
      · intro c _ hc
        rw [ite_eq_right (Ne.symm hc)]
      · simp
    simp_rw [hSel]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun c _=>?_)
    have hFold :
        (∑ w : AdjacentWedgeKey n,if w.c=c then U w d*Δ c d else 0)=
        (∑ w : AdjacentWedgeKey n,if w.c=c then U w d else 0)*Δ c d := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun w _=>by
        by_cases h : w.c=c <;> simp [h])
    rw [hFold]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc
      _=(∑ w : AdjacentWedgeKey n,if w.c=c ∧
          d∈openWedgeFourthLabels w.v w.a w.c ∧ nativeAdjacentOpenMask g w d then
          |K w| * E d w.a else 0) := by
        refine Finset.sum_congr rfl (fun w _=>?_)
        by_cases h : w.c=c <;> simp [U,keep,h]
      _≤_ := h₁ c d
  have hSum₂ (d : Fin n) :
      (∑ w : AdjacentWedgeKey n,V w d*Δ d w.a) ≤ ∑ a : Fin n,M₂*Δ d a := by
    have hSel (w : AdjacentWedgeKey n) :
        V w d*Δ d w.a=∑ a : Fin n,if w.a=a then V w d*Δ d a else 0 := by
      rw [Finset.sum_eq_single w.a]
      · simp
      · intro a _ ha
        rw [ite_eq_right (Ne.symm ha)]
      · simp
    simp_rw [hSel]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun a _=>?_)
    have hFold :
        (∑ w : AdjacentWedgeKey n,if w.a=a then V w d*Δ d a else 0)=
        (∑ w : AdjacentWedgeKey n,if w.a=a then V w d else 0)*Δ d a := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun w _=>by
        by_cases h : w.a=a <;> simp [h])
    rw [hFold]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc
      _=(∑ w : AdjacentWedgeKey n,if w.a=a ∧
          d∈openWedgeFourthLabels w.v w.a w.c ∧ nativeAdjacentOpenMask g w d then
          |K w| * E w.c d else 0) := by
        refine Finset.sum_congr rfl (fun w _=>?_)
        by_cases h : w.a=a <;> simp [V,keep,h]
      _≤_ := h₂ a d
  have hExpand :
      (∑ w : AdjacentWedgeKey n,∑ d∈openWedgeFourthLabels w.v w.a w.c,
        if nativeAdjacentOpenMask g w d then |K w*(L w.c d*L d w.a-B w.c d*B d w.a)| else 0)=
      ∑ w : AdjacentWedgeKey n,∑ d : Fin n,
        if keep w d then |K w*(L w.c d*L d w.a-B w.c d*B d w.a)| else 0 := by
    apply Finset.sum_congr rfl
    intro w _
    have extend (A : Finset (Fin n)) (f : Fin n → ℝ) :
        (∑ d∈A,f d) = ∑ d, if d∈A then f d else 0 := by
      rw [←Finset.sum_filter]
      exact Finset.sum_congr (by ext; simp) (fun _ _=>rfl)
    rw [extend]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : d∈openWedgeFourthLabels w.v w.a w.c <;> simp [keep,h]
  rw [hExpand]
  calc
    _≤∑ w : AdjacentWedgeKey n,∑ d : Fin n,(U w d*Δ w.c d+V w d*Δ d w.a) :=
      Finset.sum_le_sum (fun w _=>Finset.sum_le_sum (fun d _=>hPt w d))
    _=(∑ d : Fin n,∑ w : AdjacentWedgeKey n,U w d*Δ w.c d) +
      (∑ d : Fin n,∑ w : AdjacentWedgeKey n,V w d*Δ d w.a) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
    _≤(∑ d : Fin n,∑ c : Fin n,M₁*Δ c d)+(∑ d : Fin n,∑ a : Fin n,M₂*Δ d a) :=
      add_le_add (Finset.sum_le_sum (fun d _=>hSum₁ d)) (Finset.sum_le_sum (fun d _=>hSum₂ d))
    _=_ := by
      rw [show (∑ d : Fin n,∑ c : Fin n,M₁*Δ c d)=
        (∑ c : Fin n,∑ d : Fin n,M₁*Δ c d) by exact Finset.sum_comm]
      simp only [←Finset.mul_sum,←add_mul,Δ]

#print axioms adjacent_open_native_passive_debt_of_target_rows
end
end JSP960.TrueFourCycle

module

public import TrueFourCycleEffectiveSignedPrefixOccupied
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Multiply the grouped long-left remainder by a fixed centre/right
factor. The choice of a one-entry closing matrix obtains the pointwise
bound without expanding the signed remainder. -/
theorem effective_signed_prefix_with_right_factor
    (F : ℝ→EffectiveEucEnd I) (hF : Continuous F)
    {C : ℝ} (hC : 0≤C) (hFb : ∀ t, ‖F t‖≤C) (k : ℕ)
    {S a b d P Q : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤S)
    (hd : 0≤d) (hP0 : 0≤P) (M H : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (hFlat : ∀ ts : List ℝ, ts.length=k+1 → ∀ i j,
      |(ts.map (fun t=>effectiveOperatorMatrix (F t))).prod i j|≤d)
    (hP : ∀ t∈Icc a b,∀ j,columnAbs (effectiveOperatorMatrix (effectiveOrderedEvolution false a F t)) j≤P)
    (hQ : ∀ j,columnAbs H j≤Q) :
    let E := effectiveOrderedEvolution false a F
    let R := effectiveOperatorMatrix (E b -
      ∑ l ∈ Finset.range (k+1), orderedLinkDyson false a F (fun _=>E a) l b)
    (∑ i,∑ j,M i j * |(R*H) i j|) ≤
      (∑ i,∑ j,M i j) * (d*(((b-a)^(k+1)/((k+1).factorial:ℝ))*P)) * Q := by
  let E := effectiveOrderedEvolution false a F
  let R := effectiveOperatorMatrix (E b -
    ∑ l ∈ Finset.range (k+1), orderedLinkDyson false a F (fun _=>E a) l b)
  let V := ((b-a)^(k+1)/((k+1).factorial:ℝ))*P
  have hEntry (i j : I) : |R i j|≤d*V := by
    let m : Matrix I I ℝ := fun x y=>if x=i then if y=j then 1 else 0 else 0
    have hnon : ∀ x y, (0:ℝ) ≤ m x y := by
      intro x y
      change (0:ℝ) ≤ (if x=i then if y=j then 1 else 0 else 0)
      split_ifs <;> norm_num
    have h := effective_signed_prefix_occupied F hF hC hFb k ha hab hb hd m hnon hFlat hP
    simpa [m,R,E,V,ite_mul,Finset.sum_ite_eq',eq_comm] using h
  change (∑ i,∑ j,M i j * |(R*H) i j|) ≤ _ * (d*V) * Q
  have hV : 0≤d*V := by
    have hh : 0≤b-a := sub_nonneg.mpr hab
    dsimp [V]
    positivity
  rw [mul_assoc]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left
      (effective_product_flat_entry_col R H hV hEntry hQ i j) (hM i j)

#print axioms effective_signed_prefix_with_right_factor
end
end JSP960.TrueFourCycle


module

public import RemovalTerminalLawEarlyTrackingBFLRoleFeedbackBudget
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open scoped BigOperators

/-- On a single realized host, the signed prefix variables give the
whole ladder's relative count by an exact telescoping sum. -/
theorem bflRelative_ladder_telescopes
    (j : ℕ) (W S q : ℕ→ℝ)
    (hS : ∀ i≤j,0<S i)
    (hq : ∀ i<j,S (i+1)=q i*S i) :
    |W j/S j-W 0/S 0| ≤
      ∑ i∈Finset.range j,|W (i+1)-q i*W i|/S (i+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hJ : 0 < S j := hS j (by omega)
    have hJ' : 0 < S (j+1) := hS (j+1) (by omega)
    have hqJ := hq j (by omega)
    have hPrev := ih (fun i hi => hS i (by omega)) (fun i hi => hq i (by omega))
    have hEq : W (j+1)/S (j+1)-W j/S j =
      (W (j+1)-q j*W j)/S (j+1) := by
      field_simp [hJ.ne',hJ'.ne']
      rw [hqJ]
      ring
    rw [Finset.sum_range_succ]
    rw [show W (j+1)/S (j+1)-W 0/S 0 =
      (W j/S j-W 0/S 0)+(W (j+1)/S (j+1)-W j/S j) by ring,hEq]
    refine (abs_add_le _ _).trans (add_le_add hPrev ?_)
    rw [abs_div,abs_of_pos hJ']

/-- Relative count control on a finite prefix ladder uses only the child
strips of that ladder, without circularly assuming its count asymptotic. -/
theorem bflRelative_ladder_from_strips
    (j : ℕ) (W S q w : ℕ→ℝ) (ζ : ℝ)
    (hS : ∀ i≤j,0<S i)
    (hq : ∀ i<j,S (i+1)=q i*S i)
    (h0 : W 0=S 0)
    (hX : ∀ i<j, |W (i+1)-q i*W i|≤w i*ζ*S (i+1)) :
    |W j/S j-1|≤ζ*(∑ i∈Finset.range j,w i) := by
  have h := bflRelative_ladder_telescopes j W S q hS hq
  rw [h0,div_self (hS 0 (by omega)).ne'] at h
  refine h.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [div_le_iff₀ (hS (i+1) (by omega)),mul_comm ζ (w i)]
  exact hX i hi'

end JSP960.RemovalTerminalLaw

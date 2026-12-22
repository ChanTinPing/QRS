module

public import TrueFourCycleFreshShortMovingDegreeFromCodegree
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def offFreshCodegError (A : V→V→ℝ) (h : ℝ) (x y : V) : ℝ :=
  if x=y then 0 else signedSquare A x y-h

theorem off_fresh_codeg_error_assemble (A : V→V→ℝ) (h : ℝ)
    (hDiag : ∀ x,signedSquare A x x=offFreshAdjRow A x) (x y : V) :
    signedSquare A x y =
      (if x=y then offFreshAdjRow A x-h else 0)+h+offFreshCodegError A h x y := by
  by_cases he : x=y
  · subst y
    simp [offFreshCodegError,hDiag]
  · simp [offFreshCodegError,he]

theorem off_fresh_moving_degree_residual_exact (A : V→V→ℝ) (h : ℝ)
    (hDiag : ∀ x,signedSquare A x x=offFreshAdjRow A x) (x : V) :
    let d := offFreshAdjRow A
    let err := offFreshCodegError A h
    (Fintype.card V:ℝ)*h*d x-h*(∑ y,d y) =
      (d x)^2-(∑ y,A x y*d y)+(∑ y,err x y*d y)-
        (∑ y,A x y*(∑ z,err y z)) := by
  intro d err
  have hRow (y : V) : (∑ z,signedSquare A y z)=
      d y+((Fintype.card V:ℝ)-1)*h+(∑ z,err y z) := by
    simp_rw [off_fresh_codeg_error_assemble A h hDiag]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring
  have hRight : (∑ y,signedSquare A x y*d y)=
      (d x-h)*d x+h*(∑ y,d y)+(∑ y,err x y*d y) := by
    simp_rw [off_fresh_codeg_error_assemble A h hDiag]
    simp only [add_mul,Finset.sum_add_distrib,←Finset.mul_sum,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rfl
  have hLeft : (∑ y,A x y*(∑ z,signedSquare A y z))=
      (∑ y,A x y*d y)+d x*(((Fintype.card V:ℝ)-1)*h)+
        (∑ y,A x y*(∑ z,err y z)) := by
    simp_rw [hRow,mul_add,Finset.sum_add_distrib]
    rw [←Finset.sum_mul]
    rfl
  have h := off_fresh_adj_square_row_assoc A x
  rw [hLeft,hRight] at h
  linarith only [h]

/-- Energy-free degree upgrade at the exact moving all-pair width.
No external degree corridor is used beyond the elementary bound
that a Boolean row has at most N entries. -/
theorem off_fresh_moving_degree_from_all_pair_errors [Nonempty V]
    (A : V→V→ℝ) (h ε : ℝ) (hh : 0<h) (hε : 0≤ε)
    (hSmall : ε+1/h≤1/4)
    (hA : ∀ x y,0≤A x y ∧ A x y≤1)
    (hDiag : ∀ x,signedSquare A x x=offFreshAdjRow A x)
    (hPair : ∀ x y,x≠y→|signedSquare A x y-h|≤ε*h)
    (x : V) :
    let d := offFreshAdjRow A
    let p := (∑ y,d y)/(Fintype.card V:ℝ)
    |d x-p|≤(3*ε+2/h)*p := by
  intro d p
  let N : ℝ := Fintype.card V
  let E := offFreshCodegError A h
  have hN : 0<N := by
    change (0:ℝ)<(Fintype.card V:ℝ)
    exact_mod_cast (show 0<Fintype.card V from Fintype.card_pos)
  have hd (x : V) : 0≤d x := Finset.sum_nonneg (fun y _=>(hA x y).1)
  have hdu (x : V) : d x≤N := by
    unfold d offFreshAdjRow
    exact (Finset.sum_le_sum (g:=fun _=>1) (fun y _=>(hA x y).2)).trans_eq (by simp [N])
  have hp : 0≤p := div_nonneg (Finset.sum_nonneg fun x _=>hd x) hN.le
  have hpp : N*p=(∑ y,d y) := by
    change N*((∑ y,d y)/N)=_
    field_simp [hN.ne']
  have hE (x y : V) : |E x y|≤ε*h := by
    by_cases hx : x=y
    · simp [E,offFreshCodegError,hx]
      exact mul_nonneg hε hh.le
    · simpa [E,offFreshCodegError,hx] using hPair x y hx
  have hErrRow (y : V) : |∑ z,E y z|≤N*(ε*h) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun z _=>hE y z)).trans_eq (by simp [N,nsmul_eq_mul])
  have hT : |∑ y,E x y*d y|≤ε*h*(∑ y,d y) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [abs_mul,abs_of_nonneg (hd y)]
    exact mul_le_mul_of_nonneg_right (hE x y) (hd y)
  have hL : |∑ y,A x y*(∑ z,E y z)|≤N*(ε*h)*d x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    change (∑ y,|A x y*(∑ z,E y z)|)≤N*(ε*h)*(∑ y,A x y)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [abs_mul,abs_of_nonneg (hA x y).1,mul_comm]
    exact mul_le_mul_of_nonneg_right (hErrRow y) (hA x y).1
  have hP : 0≤∑ y,A x y*d y := Finset.sum_nonneg
    (fun y _=>mul_nonneg (hA x y).1 (hd y))
  have hPu : (∑ y,A x y*d y)≤N*d x := by
    change _≤N*(∑ y,A x y)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [mul_comm N]
    exact mul_le_mul_of_nonneg_left (hdu y) (hA x y).1
  have hBal : |(d x)^2-(∑ y,A x y*d y)|≤N*d x := by
    have hu : (d x)^2≤N*d x := by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hdu x) (hd x)
    exact abs_le.mpr ⟨by linarith only [hPu,sq_nonneg (d x)],by linarith only [hu,hP]⟩
  have hEq := off_fresh_moving_degree_residual_exact A h hDiag x
  change N*h*d x-h*(∑ y,d y)=_ at hEq
  have hs : |N*h*(d x-p)|≤N*d x+ε*h*(N*p)+N*(ε*h)*d x := by
    rw [show N*h*(d x-p)=N*h*d x-h*(∑ y,d y) by rw [←hpp]; ring, hEq,hpp]
    exact (abs_sub _ _).trans (by
      have ha := abs_add_le ((d x)^2-(∑ y,A x y*d y)) (∑ y,E x y*d y)
      linarith only [hBal,hT,hL,ha])
  apply off_fresh_moving_degree_scalar hp (hd x) hε hh hSmall
  rw [abs_mul,abs_of_pos (mul_pos hN hh)] at hs
  apply (mul_le_mul_iff_right₀ (mul_pos hN hh)).mp
  calc
    _ ≤ _ := hs
    _ = N*h*(ε*(d x+p)+(d x)/h) := by field_simp [hh.ne']; ring

end
end JSP960.TrueFourCycle

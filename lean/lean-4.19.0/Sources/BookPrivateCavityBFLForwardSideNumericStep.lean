module

public import BookPrivateCavityBFLForwardSideNormalized
public import BookPrivateCavityBFLForwardScaling
@[expose] public section

namespace JSP960.BookPrivateCavity

/-- Pointwise normalized drift/noise budgets for the bounded side count,
in physical parameters (mass m, codegree D, copy scale S) rather than
free user-supplied martingale clocks. -/
theorem bfl_side_step_numeric {m D S S' eps xi : ℝ}
    (hm : 0<m) (hD : 0<D) (hS : 0<S) (hRat : S/2≤S')
    (heps : 0≤eps) (heps1 : eps≤1/2) (hXi : 0≤xi) (hXiS : 1≤xi*S)
    (q v : ℕ) :
    let L := m*D/6;
    let R := 2*eps*D;
    let C := 2*S;
    let J := 3*(v:ℝ)*(xi*S)+1;
    let d := 3*(q:ℝ)*C/m+C*(q:ℝ)*R/L;
    let b := (C*((q:ℝ)*R+(q.choose 2:ℝ))/L+
      C*(q.choose 2:ℝ)*(3/m)^2)/S';
    b ≤ (48*(q:ℝ)*eps+24*(q:ℝ)^2/D)/m+36*(q:ℝ)^2/m^2 ∧
    J*d/S'^2 ≤ 72*(q:ℝ)*(3*(v:ℝ)+1)*xi/m ∧
    J≤(3*(v:ℝ)+1)*xi*S := by
  dsimp only
  let L := m*D/6
  let R := 2*eps*D
  let C := 2*S
  let J := 3*(v:ℝ)*(xi*S)+1
  let d := 3*(q:ℝ)*C/m+C*(q:ℝ)*R/L
  let b := (C*((q:ℝ)*R+(q.choose 2:ℝ))/L+C*(q.choose 2:ℝ)*(3/m)^2)/S'
  change b≤_ ∧ J*d/S'^2≤_ ∧ J≤_
  have hS' : 0<S' := by linarith
  have hq0 : (0:ℝ)≤q := Nat.cast_nonneg _
  have hQ : (q.choose 2:ℝ)≤(q:ℝ)^2 := by
    exact_mod_cast (Nat.choose_le_pow q 2)
  have hB0 : 0 ≤ C*((q:ℝ)*R+(q.choose 2:ℝ))/L + C*(q.choose 2:ℝ)*(3/m)^2 := by
    unfold C R L
    positivity
  have hJ : J≤(3*(v:ℝ)+1)*xi*S := by
    dsimp [J]
    linarith only [hXiS]
  have hd : d≤18*(q:ℝ)*S/m := by
    have h : 24*(q:ℝ)*eps*S ≤ 12*(q:ℝ)*S := by
      nlinarith only [mul_le_mul_of_nonneg_right heps1 (show 0≤24*(q:ℝ)*S by positivity)]
    have he : d=(6*(q:ℝ)*S+24*(q:ℝ)*eps*S)/m := by
      unfold d C R L
      field_simp [hm.ne',hD.ne']
      ring
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith only [h]) hm.le
  have hd0 : 0≤d := by unfold d C R L; positivity
  have hJ0 : 0≤J := by unfold J; positivity
  refine ⟨?_,?_,hJ⟩
  · unfold b
    refine (div_le_div_of_nonneg_left hB0 (by positivity : 0 < S/2) hRat).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right hQ (show 0≤2*S/L by unfold L; positivity)
    have h₂ := mul_le_mul_of_nonneg_right hQ (show 0≤2*S*(3/m)^2 by positivity)
    have hExp : (C*((q:ℝ)*R+(q.choose 2:ℝ))/L+C*(q.choose 2:ℝ)*(3/m)^2)/(S/2) =
        (48*(q:ℝ)*eps+24*(q.choose 2:ℝ)/D)/m+36*(q.choose 2:ℝ)/m^2 := by
      unfold C R L
      field_simp [hm.ne',hD.ne',hS.ne']
      ring
    rw [hExp]
    exact add_le_add
      (div_le_div_of_nonneg_right (add_le_add_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num)) hD.le) _) hm.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num)) (sq_nonneg _))
  · have hPow := pow_le_pow_left₀ (show 0≤S/2 by positivity) hRat 2
    refine ((div_le_div_of_nonneg_left (mul_nonneg hJ0 hd0) (by positivity : 0<(S/2)^2)
      hPow).trans (div_le_div_of_nonneg_right (mul_le_mul hJ hd hd0 (by positivity)) (by positivity))).trans_eq ?_
    field_simp [hm.ne',hS.ne']
    ring

end JSP960.BookPrivateCavity


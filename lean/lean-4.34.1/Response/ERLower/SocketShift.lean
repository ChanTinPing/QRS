module

public import Response.ERLower.Mixture
@[expose] public section

open Finset Real Response.ER Response.ER.Profile
noncomputable section
namespace Response.ERLower

theorem mass_factorial_two {d : ℝ} (hd : 0 ≤ d) :
    HasSum (fun j => poissonMass d j * ((j : ℝ) * ((j : ℝ)-1))) (d^2) := by
  rw [← hasSum_nat_add_iff' 2]
  norm_num [Finset.sum_range_succ]
  have h := (mass_total hd).mul_left (d^2)
  rw [mul_one] at h
  apply h.congr_fun
  intro j
  simp only [poissonMass, show j+2 = (j+1)+1 by omega, Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  ring

theorem mass_centered_sq {d : ℝ} (hd : 0 ≤ d) :
    HasSum (fun j => poissonMass d j * ((j : ℝ)-d)^2) d := by
  have h := (((mass_factorial_two hd).add (mass_mean hd)).sub
    ((mass_mean hd).mul_left (2*d))).add ((mass_total hd).mul_right (d^2))
  rw [show d^2+d-2*d*d+1*d^2 = d by ring] at h
  exact h.congr_fun fun j => by ring

/-- The only degree-to-socket error paid by a bounded normalized overlap
coordinate is the Poisson mean absolute deviation, at most d^(-1/2). -/
theorem poisson_socket_shift {A : Type} [Fintype A] {k d : ℝ} (hd : 0 < d) (hk : 0 ≤ k)
    {q : ℕ → Probe.Law A} {p : Probe.Law A} (a : A)
    (hq : ∀ j, k * (q j).w a ≤ 1)
    (hmix : HasSum (fun j => (poissonMass d j * (j : ℝ)) * (q j).w a) (d * p.w a)) :
    |k * p.w a - k * (∑' j, poissonMass d j * (q j).w a)| ≤ 1/√d := by
  have hsq : 0 < √d := sqrt_pos.mpr hd
  have hw (j : ℕ) : 0 ≤ poissonMass d j := by unfold poissonMass; positivity
  have hv : HasSum (fun j => poissonMass d j * (q j).w a) (∑' j, poissonMass d j * (q j).w a) := by
    apply Summable.hasSum
    apply Summable.of_nonneg_of_le _ _ (mass_total hd.le).summable
    · exact fun j => mul_nonneg (hw j) ((q j).nonneg a)
    · exact fun j => mul_le_of_le_one_right (hw j) (law_weight_le_one (q j) a)
  have hS : HasSum (fun j => poissonMass d j * ((j : ℝ)/d * (q j).w a)) (p.w a) := by
    have h := hmix.mul_left d⁻¹
    rw [show d⁻¹*(d*p.w a)=p.w a by field_simp] at h
    exact h.congr_fun (fun j => by ring)
  have hD : HasSum
      (fun j => (poissonMass d j) * (k*(q j).w a) * ((j : ℝ)/d-1))
      (k*p.w a-k*(∑' j, poissonMass d j * (q j).w a)) := by
    exact ((hS.mul_left k).sub (hv.mul_left k)).congr_fun (fun j => by ring)
  have hb : HasSum (fun j => poissonMass d j * (((j : ℝ)-d)^2 + d)/(2*d*√d)) (1/√d) := by
    have h := ((mass_centered_sq hd.le).add ((mass_total hd.le).mul_right d)).div_const (2*d*√d)
    rw [show (d+1*d)/(2*d*√d)=1/√d by field_simp; ring] at h
    exact h.congr_fun (fun j => by ring)
  rw [← Real.norm_eq_abs]
  apply hD.norm_le_of_bounded hb
  intro j
  have hval : |(j : ℝ)/d-1| ≤ (((j : ℝ)-d)^2+d)/(2*d*√d) := by
    rw [show (j : ℝ)/d-1 = ((j : ℝ)-d)/d by field_simp, abs_div,abs_of_pos hd]
    rw [show (((j : ℝ)-d)^2+d)/(2*d*√d) = ((((j : ℝ)-d)^2+d)/(2*√d))/d by ring]
    apply div_le_div_of_nonneg_right _ hd.le
    rw [le_div_iff₀ (by positivity : 0 < 2*√d)]
    nlinarith only [sq_nonneg (|(j : ℝ)-d| - √d),sq_abs ((j : ℝ)-d),sq_sqrt hd.le]
  have hkq : 0 ≤ k*(q j).w a := mul_nonneg hk ((q j).nonneg a)
  rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (hw j),abs_of_nonneg hkq]
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hq j)) (hw j)).trans
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hval (hw j)

end Response.ERLower

#print axioms Response.ERLower.mass_centered_sq
#print axioms Response.ERLower.poisson_socket_shift

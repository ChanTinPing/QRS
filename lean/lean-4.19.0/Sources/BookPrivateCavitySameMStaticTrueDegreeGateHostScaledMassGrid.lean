module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostMassGrid
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset JSP960.BookPrivateCavity
open scoped BigOperators
noncomputable section

theorem degree_gate_prefix_grid_scaled_early (N M C : ℝ) (E : ℕ)
    (hN : 0<N) (hM : 0<M) (hM' : M≤N^2) (hC : 0≤C) (hE : 0<M-3*(E:ℝ)) :
    let p := fun i : ℕ=>(M-3*(i:ℝ))/M
    (∑ i∈range E,C/(N^2*(p i)^3))≤C/(6*(p E)^2) := by
  intro p
  let x := M-3*(E:ℝ)
  have hEq (i : ℕ) : C/(N^2*(p i)^3)=C*M^3/N^2*(1/(M-3*(i:ℝ))^3) := by
    dsimp [p]
    rw [div_pow,div_mul_eq_div_div,div_div_eq_mul_div]
    simp only [div_eq_mul_inv]
    ring
  rw [sum_congr rfl (fun i _=>hEq i),←mul_sum]
  have H := degree_gate_mass_grid_inverse_three M E hE
  have hH : (∑ i∈range E,1/(M-3*(i:ℝ))^3)≤1/x^2/6 := by
    refine H.trans ?_
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact sub_le_self _ (by positivity)
  refine (mul_le_mul_of_nonneg_left hH (by positivity)).trans ?_
  have hh : C*(M/N^2)≤C := mul_le_of_le_one_right hC (by rw [div_le_iff₀ (by positivity)]; simpa using hM')
  have hz := mul_le_mul_of_nonneg_right hh (show 0≤1/(6*(p E)^2) by positivity)
  convert hz using 1
  · dsimp [p,x]
    field_simp [hN.ne',hM.ne',hE.ne']
    ring
  · ring

theorem degree_gate_prefix_grid_scaled_noise (N M C : ℝ) (H : ℕ)
    (hN : 0<N) (hM : 0<M) (hM' : M≤N^2) (hC : 0≤C) (hH : 0<M-3*(H:ℝ)) :
    let p := fun i : ℕ=>(M-3*(i:ℝ))/M
    (∑ i∈range H,C/(N*(p i)^2))≤C*N/(3*p H) := by
  intro p
  let x := M-3*(H:ℝ)
  have hEq (i : ℕ) : C/(N*(p i)^2)=C*M^2/N*(1/(M-3*(i:ℝ))^2) := by
    dsimp [p]
    rw [div_pow,div_mul_eq_div_div,div_div_eq_mul_div]
    simp only [div_eq_mul_inv]
    ring
  rw [sum_congr rfl (fun i _=>hEq i),←mul_sum]
  have hSeries := degree_gate_mass_grid_inverse_two M H hH
  have hH' : (∑ i∈range H,1/(M-3*(i:ℝ))^2)≤1/x/3 :=
    hSeries.trans (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hH' (by positivity)).trans ?_
  have hh : C*(M/N)≤C*N := by
    apply mul_le_mul_of_nonneg_left _ hC
    exact (div_le_iff₀ hN).mpr (hM'.trans_eq (by ring))
  have hz := mul_le_mul_of_nonneg_right hh (show 0≤1/(3*p H) from
    div_nonneg (by norm_num) (mul_nonneg (by norm_num) (div_nonneg hH.le hM.le)))
  convert hz using 1
  · dsimp [p,x]
    field_simp [hN.ne',hM.ne',hH.ne']
    ring
  · ring

theorem degree_gate_prefix_grid_scaled_harmonic (N M C : ℝ) (H : ℕ)
    (hN : 0<N) (hM : 0<M) (hM' : M≤N^2) (hC : 0≤C) (hH : 0<M-3*(H:ℝ)) :
    let p := fun i : ℕ=>(M-3*(i:ℝ))/M
    (∑ i∈range H,C/(N*Real.sqrt (Real.sqrt N)*p i))≤
      (C*N/Real.sqrt (Real.sqrt N))*((Real.log M-Real.log (M-3*(H:ℝ)))/3) := by
  intro p
  let z := Real.sqrt (Real.sqrt N)
  have hz : 0<z := by dsimp [z]; positivity
  have hEq (i : ℕ) : C/(N*z*p i)=(C*M/(N*z))*(1/(M-3*(i:ℝ))) := by
    dsimp [p]
    rw [div_mul_eq_div_div,div_div_eq_mul_div]
    simp only [div_eq_mul_inv]
    ring
  change (∑ i∈range H,C/(N*z*p i))≤_
  rw [sum_congr rfl (fun i _=>hEq i),←mul_sum]
  have hHar := bflNoise_harmonic_mass M H hH
  have hLog0 : 0≤(Real.log M-Real.log (M-3*(H:ℝ)))/3 :=
    (sum_nonneg fun i hi=>by
      have hh : (i:ℝ)≤H := by exact_mod_cast (mem_range.mp hi).le
      exact div_nonneg (by norm_num) (show 0≤M-3*(i:ℝ) by linarith)).trans hHar
  refine (mul_le_mul_of_nonneg_left hHar (by positivity)).trans ?_
  have hCoef : C*M/(N*z)≤C*N/z := by
    rw [show C*N/z=C*N^2/(N*z) by field_simp [hN.ne',hz.ne']; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM' hC) (by positivity)
  exact mul_le_mul_of_nonneg_right hCoef hLog0

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

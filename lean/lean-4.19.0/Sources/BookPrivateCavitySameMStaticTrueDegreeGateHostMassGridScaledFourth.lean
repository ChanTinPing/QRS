module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostMassGridFourth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators

theorem degree_gate_mass_grid_scaled_four (m C : ℝ) (j : ℕ)
    (hm : 0<m) (hC : 0≤C) (hj : 0<m-3*(j:ℝ)) :
    let p := fun i : ℕ=>(m-3*(i:ℝ))/m
    (∑ i∈range j,C/(p i)^4)≤C*m/(9*(p j)^3) := by
  intro p
  have hEq (i : ℕ) : C/(p i)^4=C*m^4*(1/(m-3*(i:ℝ))^4) := by
    dsimp [p]
    rw [div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [sum_congr rfl (fun i _=>hEq i),←mul_sum]
  have hSeries := degree_gate_mass_grid_inverse_four m j hj
  have hS : (∑ i∈range j,1/(m-3*(i:ℝ))^4)≤(1/(m-3*(j:ℝ))^3)/9 :=
    hSeries.trans (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq ?_
  dsimp [p]
  field_simp [hm.ne',hj.ne']
  ring

theorem degree_gate_mass_grid_scaled_square_interval (m C : ℝ) (j k : ℕ)
    (hm : 0<m) (hC : 0≤C) (hjk : j≤k) (hk : 0≤m-3*(k:ℝ)) :
    let p := fun i : ℕ=>(m-3*(i:ℝ))/m
    (∑ i∈range (k-j),C*(p (j+i))^2) ≤ C*m*(p j)^3/3 := by
  intro p
  have he : (j:ℝ)+((k-j:ℕ):ℝ)=k := by
    exact_mod_cast Nat.add_sub_of_le hjk
  have h0 : 0≤(m-3*(j:ℝ))-3*((k-j:ℕ):ℝ) := by linarith
  have hEq (i : ℕ) : C*(p (j+i))^2 = C/m^2*((m-3*(j:ℝ))-3*(i:ℝ))^2 := by
    dsimp [p]
    push_cast
    rw [show m-3*((j:ℝ)+(i:ℝ))=(m-3*(j:ℝ))-3*(i:ℝ) by ring,div_pow]
    simp only [div_eq_mul_inv]
    ring
  rw [sum_congr rfl (fun i _=>hEq i),←mul_sum]
  have hSeries := degree_gate_mass_grid_square (m-3*(j:ℝ)) (k-j) h0
  have hS := hSeries.trans (div_le_div_of_nonneg_right
    (sub_le_self ((m-3*(j:ℝ))^3) (pow_nonneg h0 3)) (by norm_num : (0:ℝ)≤3))
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq ?_
  dsimp [p]
  field_simp [hm.ne']
  ring

end JSP960.BookPrivateCavity.SameM.DegreeEnergy


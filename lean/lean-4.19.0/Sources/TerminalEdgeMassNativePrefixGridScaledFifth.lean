module

public import TerminalEdgeMassNativePrefixGridFifth
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMassGridScaledFourth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators

theorem degree_gate_mass_grid_scaled_five (m C : ℝ) (j : ℕ)
    (hm : 0<m) (hC : 0≤C) (hj : 0<m-3*(j:ℝ)) :
    let p := fun i : ℕ=>(m-3*(i:ℝ))/m
    (∑ i∈range j,C/(p i)^5)≤C*m/(12*(p j)^4) := by
  intro p
  have hEq (i : ℕ) : C/(p i)^5=C*m^5*(1/(m-3*(i:ℝ))^5) := by
    dsimp [p]
    rw [div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [sum_congr rfl (fun i _=>hEq i),←mul_sum]
  have hSeries := degree_gate_mass_grid_inverse_five m j hj
  have hS : (∑ i∈range j,1/(m-3*(i:ℝ))^5)≤(1/(m-3*(j:ℝ))^4)/12 :=
    hSeries.trans (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq ?_
  dsimp [p]
  field_simp [hm.ne',hj.ne']
  ring

end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import ERMixLowBlock
@[expose] public section

/-! Exact likelihood moments via calibration before averaging over the
degree. The centred scalar remains valid for random priors. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Low
variable (h : Scale k d) (B : Finset (Fin k))

def shift (a : Fin k) (z : G.D × G.X) := (P G a z - p G z)/(1-p G z)
def gamma (a b : Fin k) :=
  (k:ℝ) * avg G.joint (fun z => shift G a z * shift G b z)

theorem shift_zero (a : Fin k) : avg G.joint (shift G a) = 0 := by
  rw [G.avg_pair]
  have f (j) : avg (G.v j) (fun x => shift G a (j,x)) = 0 := by
    simp only [shift,p,div_eq_mul_inv,scale_right,avg_sub,avg_const,cal,sub_self,zero_mul]
  simp only [f,avg_const]

include h

theorem small_p (z : G.D × G.X) : p G z ≤ 1/2 :=
  (p_unit G z).2.trans (one_div_le_one_div_of_le (by norm_num) (by linarith [h.huge]))

theorem L_eq (a : Fin k) : L G a = product G (fun z => 1-shift G a z) := by
  funext s
  unfold L A A₀ product
  rw [← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hp : 0 < 1-p G (s.2 i) := by linarith [small_p G h (s.2 i)]
  unfold shift
  field_simp
  ring

theorem E_L (a : Fin k) : E G d (L G a) = 1 := by
  rw [L_eq G h a,E_prod,avg_sub,avg_const,shift_zero,sub_zero,sub_self,mul_zero,exp_zero]

theorem E_LL (a b : Fin k) :
    E G d (fun s => L G a s * L G b s) = exp (d / k * gamma G a b) := by
  rw [L_eq G h a,L_eq G h b]
  have eq : (fun s => product G (fun z => 1-shift G a z) s *
      product G (fun z => 1-shift G b z) s) =
      product G (fun z => 1 - (shift G a z + shift G b z) + shift G a z * shift G b z) := by
    funext s
    unfold product
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => by ring
  rw [eq,E_prod,Probe.add,avg_sub,Probe.add,avg_const,shift_zero,shift_zero,gamma]
  have kp := h.kp
  congr 1
  field_simp
  ring

theorem gamma_le (a b : Fin k) : gamma G a b ≤ 4 * t G a b := by
  rw [gamma,t,mul_left_comm,G.avg_pair,G.avg_pair,← Probe.scale G.u 4]
  apply mul_le_mul_of_nonneg_left _ h.kp.le
  apply Probe.mono
  intro j
  let y := (1-G.bare j)/(k:ℝ)
  have yp : y ≤ 1/2 :=
    (div_le_div_of_nonneg_right (sub_le_self _ (G.base j).property.1) h.kp.le).trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith [h.huge]))
  have den : 0 < (1-y)^2 := sq_pos_of_pos (by linarith)
  have fe (x) : shift G a (j,x) * shift G b (j,x) =
      (P G a (j,x)*P G b (j,x) - y*(P G a (j,x) + P G b (j,x)) + y^2) * ((1-y)^2)⁻¹ := by
    change (P G a (j,x)-y)/(1-y) * ((P G b (j,x)-y)/(1-y)) = _
    rw [div_mul_div_comm,← sq,div_eq_mul_inv]; ring
  simp_rw [fe]
  rw [scale_right,Probe.add,avg_sub,Probe.scale,Probe.add,avg_const,cal,cal]
  let w := avg (G.v j) (fun x => P G a (j,x) * P G b (j,x))
  have nw : 0 ≤ w := Probe.nonneg _ fun x => mul_nonneg (P_unit G a (j,x)).1 (P_unit G b (j,x)).1
  change (w - y*(y+y) + y^2) * ((1-y)^2)⁻¹ ≤ 4*w
  rw [← div_eq_mul_inv,div_le_iff₀ den]
  have ll : 1/4 ≤ (1-y)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ll nw]

#print axioms gamma_le

end Low
end Response.ERLower.Mixed

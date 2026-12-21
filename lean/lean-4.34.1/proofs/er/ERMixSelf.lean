module

public import ERMixRate
public import ERMixProduct2
@[expose] public section

/-! The one-colour entropy deficit under a marked absence.
The mark uses the continuous zero convention for the weighted loss. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

def deficit (a : Fin k) := r G - g G a
def loss (a : Fin k) (z : G.D × G.X) := -log (1 - P G a z)
def rel (a : Fin k) (z : G.D × G.X) := (1 - P G a z) / (1 - p G z)
def jointRel (a b : Fin k) (z : G.D × G.X) := (1 - P G a z - P G b z) / (1 - p G z)

theorem loss_nn (a : Fin k) (z : G.D × G.X) : 0 ≤ loss G a z :=
  neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (P_unit G a z).2)
    (sub_le_self _ (P_unit G a z).1))

theorem deficit_eq (a : Fin k) :
    deficit G a = (k:ℝ) * avg G.joint (fun z => (1 - P G a z) * loss G a z) := by
  have e (z) : (1 - P G a z) * loss G a z = P G a z - gain (P G a z) := by
    unfold loss gain entropyMass
    ring
  simp only [e,avg_sub,avg_P,deficit,r,g,mul_sub]

theorem g_range (a : Fin k) : t G a a / 2 ≤ g G a ∧ g G a ≤ t G a a := by
  constructor
  · rw [t,g,mul_div_assoc,div_eq_mul_inv,←avg_right]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    exact Probe.mono _ fun z => by
      simpa only [sq,div_eq_mul_inv] using (gain_bounds (P_unit G a z)).1
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    exact Probe.mono _ fun z => by simpa only [sq] using (gain_bounds (P_unit G a z)).2.1

theorem t_le_r (a : Fin k) : t G a a ≤ r G := by
  rw [t,r,←avg_P G a]
  exact mul_le_mul_of_nonneg_left (Probe.mono _ fun z =>
    mul_le_of_le_one_right (P_unit G a z).1 (P_unit G a z).2) (Nat.cast_nonneg k)

theorem deficit_nn (a : Fin k) : 0 ≤ deficit G a :=
  sub_nonneg.mpr ((g_range G a).2.trans (t_le_r G a))

theorem L_prod (a : Fin k) : L G a = product G (rel G a) := by
  funext s
  simp only [L,A,A₀,product,rel,prod_div_distrib]

include w
theorem rel_avg (a : Fin k) : avg G.joint (rel G a) = 1 := by
  have e : rel G a = fun z => 1 - Low.shift G a z := by
    funext z
    have hp := p_survive G w z
    unfold rel Low.shift
    field_simp
    ring
  rw [e,avg_sub,avg_const,Low.shift_zero,sub_zero]

theorem jointRel_avg (a b : Fin k) :
    avg G.joint (jointRel G a b) ≤ 1 - avg G.joint (p G) := by
  rw [G.avg_pair,G.avg_pair,←avg_const G.u 1,←avg_sub]
  apply Probe.mono
  intro j
  let y := (1-G.bare j)/(k:ℝ)
  have hy : y ≤ 1/2 := (div_le_div_of_nonneg_right
    (sub_le_self _ (G.base j).property.1) w.kp.le).trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith [w.huge]))
  simp only [jointRel,p,div_eq_mul_inv,avg_right,avg_sub,avg_const,cal]
  change (1-y-y) * (1-y)⁻¹ ≤ 1-y
  rw [←div_eq_mul_inv,div_le_iff₀ (show 0 < 1-y by linarith)]
  nlinarith [sq_nonneg y]

theorem main_mark (a : Fin k) :
    d * deficit G a / k ≤ E G d (fun s => L G a s * marks G (loss G a) s) := by
  rw [L_prod,E_mark,rel_avg G w,sub_self,mul_zero,exp_zero,mul_one,deficit_eq,
    ←mul_assoc,mul_right_comm, mul_div_cancel_right₀ _ w.kp.ne']
  apply mul_le_mul_of_nonneg_left _ w.pos.le
  apply Probe.mono
  intro z
  refine mul_le_mul_of_nonneg_right ?_ (loss_nn G a z)
  rw [rel,le_div_iff₀ (p_survive G w z)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (P_unit G a z).2)
    (sub_le_self _ (p_unit G z).1)

#print axioms main_mark
end Response.ERLower.Mixed

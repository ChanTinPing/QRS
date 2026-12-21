module

public import ERMixLowSquare
@[expose] public section

/-! The same log tangent covers both block sizes, including a block
with zero mass. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Low
variable (h : Scale k d) (B : Finset (Fin k))

theorem log_tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    entropyMass x ≤ (log a - 1)*x + x^2/a := by
  by_cases h : x = 0
  · simp [h,entropyMass]
  have he := log_le_sub_one_of_pos (div_pos (hx.lt_of_ne (Ne.symm h)) ha)
  rw [Real.log_div h ha.ne'] at he
  unfold entropyMass
  rw [pow_two,mul_div_assoc]
  nlinarith only [mul_le_mul_of_nonneg_left he hx]

include h

theorem entropy_upper {a : ℝ} (ha : 0 < a) :
    E G d (fun s => entropyMass (TG h.hk G B s)) ≤
      (log a - 1)*frac B + E G d (fun s => TG h.hk G B s ^ 2)/a := by
  have ho := ok_TG h.hk G B
  have eq := E_mono h.pos.le (ho.entropy (TG_nonneg h.hk G B))
    ((ho.scale (log a-1)).add (ho.sq.div a)) (fun s => log_tangent (TG_nonneg h.hk G B s) ha)
  rw [E_add h.pos.le (ho.scale _) (ho.sq.div a),E_scale,E_TG G h B,E_div] at eq
  exact eq

theorem entropy_variance (hb : 1/2 ≤ frac B) :
    E G d (fun s => entropyMass (TG h.hk G B s)) ≤
      frac B * log (frac B) + 2*V G B d (TG h.hk G B) := by
  have hp : 0 < frac B := by linarith
  let v := V G B d (TG h.hk G B)
  have nv : 0 ≤ v := E_nonneg h.pos.le fun _ => sq_nonneg _
  have ub : v / frac B ≤ 2*v := (div_le_iff₀ hp).mpr (by nlinarith)
  have e : E G d (fun s => TG h.hk G B s ^ 2) = v + frac B ^ 2 :=
    (sub_eq_iff_eq_add.mp (V_eq G h B (ok_TG h.hk G B) (E_TG G h B)).symm)
  refine (entropy_upper G h B hp).trans ?_
  rw [e,add_div,pow_two,mul_div_cancel_right₀ _ hp.ne']
  change _ ≤ _ + 2*v
  linarith

theorem entropy_small {a : ℝ} (ha : 0 < a)
    (he : E G d (fun s => TG h.hk G B s ^ 2) ≤ frac B * a) :
    E G d (fun s => entropyMass (TG h.hk G B s)) ≤ frac B * log a := by
  exact (entropy_upper G h B ha).trans
    ((add_le_add le_rfl ((div_le_iff₀ ha).mpr he)).trans_eq (by ring))

#print axioms entropy_variance

end Low
end Response.ERLower.Mixed

module

public import ERMixLowGamma
@[expose] public section

/-! Reduction of the random squared block sums to two-colour products. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Low
variable (h : Scale k d) (B : Finset (Fin k))

include h

theorem E_sq_sum {u : Fin k → Sample G → ℝ} (hu : ∀ i, OK G (u i)) :
    E G d (fun s => (∑ i ∈ B, u i s)^2) =
    ∑ i ∈ B, ∑ j ∈ B, E G d (fun s => u i s * u j s) := by
  simp only [pow_two,sum_mul]
  simp only [mul_sum]
  rw [E_sum h.pos.le B (u:=fun i s => ∑ j ∈ B, u i s * u j s)
    (fun i _ => OK.sum B (u:=fun j s => u i s * u j s) (fun j _ => (hu i).mul (hu j)))]
  exact sum_congr rfl fun i _ => E_sum h.pos.le B (u:=fun j s => u i s * u j s)
    (fun j _ => (hu i).mul (hu j))

theorem E_R : E G d (R G B) = frac B := by
  unfold R
  rw [E_sum h.pos.le B (u:=fun i s => L G i s / k) (fun i _ => (ok_L G i).div _)]
  simp only [E_div,E_L G h,sum_const,nsmul_eq_mul,frac]
  ring

theorem E_R_sq :
    E G d (fun s => R G B s ^ 2) =
      (∑ a ∈ B, ∑ b ∈ B, exp (d / k * gamma G a b)) / (k:ℝ)^2 := by
  unfold R
  rw [E_sq_sum G h B (u:=fun i s => L G i s / k) (fun i => (ok_L G i).div _)]
  simp only [div_mul_div_comm,← sq,E_div,E_LL G h,sum_div]

theorem V_eq {f : Sample G → ℝ} (hf : OK G f) (he : E G d f = frac B) :
    V G B d f = E G d (fun s => f s ^ 2) - frac B ^ 2 := by
  unfold V
  have e s : (f s - frac B)^2 = f s ^ 2 - 2*frac B * f s + frac B ^ 2 := by ring
  simp_rw [e]
  rw [E_add h.pos.le (hf.sq.sub (hf.scale _)) (OK.const G _),
    E_sub h.pos.le hf.sq (hf.scale _),E_scale,he,E_const G h.pos.le]
  ring

#print axioms E_R_sq

end Low
end Response.ERLower.Mixed

module

public import ERMixSelf
@[expose] public section

/-! The small additive term in each allocation is charged at the
bare single-colour loss. Its expectation is uniform in the channel. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)

def bareLoss (z : G.D × G.X) := -log (1-p G z)

include w
theorem bareLoss_bounds (z : G.D × G.X) :
    bareLoss G z ∈ Set.Icc (0:ℝ) (2/k) := by
  have hp := p_survive G w z
  refine ⟨neg_nonneg.mpr (log_nonpos hp.le (sub_le_self _ (p_unit G z).1)),?_⟩
  unfold bareLoss
  have h := p_ratio G w z
  rw [one_div] at h
  linarith [one_sub_inv_le_log_of_pos hp]

theorem A₀_le (s : Sample G) : A₀ G s ≤ Z₀ w.hk G s := by
  let a : Fin k := ⟨0,by have := w.hk; omega⟩
  rw [← A₀_eq w.hk G a]
  apply Channel.mono
  intro v
  by_cases ha : a ∈ v
  · simp [ha,ER.live,(card_pos.mpr ⟨a,ha⟩).ne']
  simp only [ha,ite_false,ER.live]
  split <;> norm_num

theorem log_global (s : Sample G) : log (T w.hk G s) ≤ marks G (bareLoss G) s := by
  have m : marks G (bareLoss G) s = - log (A₀ G s) := by
    rw [A₀,product,Real.log_prod (fun i _ => (p_survive G w (s.2 i)).ne')]
    simp only [marks,bareLoss,sum_neg_distrib]
  have nn : 0 ≤ marks G (bareLoss G) s :=
    sum_nonneg fun i _ => (bareLoss_bounds G w _).1
  rcases (Z_unit G s).1.eq_or_lt with e|e
  · simpa only [T,←e,zero_div,log_zero] using nn
  rw [m,T,log_div e.ne' (Z₀_pos w.hk G s).ne']
  linarith only [log_le_log (A₀_pos w.hk G s) (A₀_le G w s),
    log_nonpos e.le (Z_unit G s).2]

theorem A_decay (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) (a : Fin k) :
    E G d (A G a) ≤ 2/(k:ℝ)^2 := by
  rw [A,E_prod,avg_sub,avg_const,avg_P]
  exact star_decay G w hw le_rfl

theorem A_charge (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1)) (a : Fin k) :
    (k:ℝ) * E G d (fun s => A G a s * marks G (bareLoss G) s) ≤ 1 := by
  rw [A,E_mark,avg_sub G.joint (fun _ => 1) (P G a),avg_const,avg_P]
  have h : avg G.joint (fun z => (1-P G a z)*bareLoss G z) ≤ 2/(k:ℝ) :=
    (Probe.mono _ (g:=fun _ => 2/(k:ℝ)) fun z =>
      (mul_le_of_le_one_left (bareLoss_bounds G w z).1
        (sub_le_self _ (P_unit G a z).1)).trans (bareLoss_bounds G w z).2).trans_eq (avg_const _ _)
  have e := mul_le_mul (mul_le_mul_of_nonneg_left h w.pos.le)
    (star_decay G w hw le_rfl) (exp_pos _).le (mul_nonneg w.pos.le (by positivity))
  apply (mul_le_mul_of_nonneg_left e w.kp.le).trans
  have kp := w.kp
  have l := tiny_rate w
  rw [←mul_div_assoc,div_le_iff₀ kp] at l
  field_simp
  nlinarith [w.hi,mul_le_mul_of_nonneg_right l kp.le,w.Lpos]

#print axioms A_charge
end Response.ERLower.Mixed

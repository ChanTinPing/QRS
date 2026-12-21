module

public import ERMixStarBounds
@[expose] public section

/-! Closure estimates for nonlinear star reads. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} (hk : 2 ≤ k) (G : Chart.Grid k) (d : ℝ)

namespace OK
variable {G} {f g : Sample G → ℝ}

theorem of_le (hg : OK G g) (hn : ∀ s, 0 ≤ f s) (h : ∀ s, f s ≤ g s) : OK G f :=
  hg.mono fun s => by rw [abs_of_nonneg (hn s)]; exact h s

theorem abs (hf : OK G f) : OK G (fun s => |f s|) := by
  obtain ⟨a,ha,h⟩ := hf
  exact ⟨a,ha,fun s => by rw [abs_abs]; exact h s⟩

theorem neg (hf : OK G f) : OK G (fun s => -f s) := by
  simpa only [neg_one_mul] using hf.scale (-1)

theorem sqrt (hf : OK G f) : OK G (fun s => Real.sqrt (f s)) := by
  refine ((OK.const G 1).add hf.abs).of_le (fun _ => Real.sqrt_nonneg _) fun s => ?_
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [le_abs_self (f s),abs_nonneg (f s)]⟩

theorem entropy (hf : OK G f) (hn : ∀ s, 0 ≤ f s) : OK G (fun s => entropyMass (f s)) :=
  ((OK.const G 1).add hf.sq).mono fun s => entropy_abs_quadratic (hn s)

end OK

theorem ok_A (a : Fin k) : OK G (A G a) := OK.prod _ _
theorem ok_AA (a b : Fin k) : OK G (AA G a b) := OK.prod _ _
theorem ok_A₀ : OK G (A₀ G) := OK.prod _ _
theorem ok_L (a : Fin k) : OK G (L G a) := by
  unfold L A A₀ product
  simp_rw [← prod_div_distrib]
  exact OK.prod G (fun z => (1-P G a z)/(1-p G z))

theorem ok_Z₀_inv : OK G (fun s => (Z₀ hk G s)⁻¹) := by
  refine ⟨2,by norm_num,fun s => ?_⟩
  rw [abs_of_nonneg (inv_nonneg.mpr (Z₀_pos hk G s).le)]
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ s.1))
  simpa only [one_div,inv_pow,inv_inv] using inv_anti₀ (by positivity) (Z₀_floor hk G s)

theorem ok_log_Z₀ : OK G (fun s => Real.log (Z₀ hk G s)) := by
  refine (ok_Z₀_inv hk G).mono fun s => ?_
  rw [abs_of_nonpos (Real.log_nonpos (Z₀_pos hk G s).le (Z₀_le_one hk G s)),← Real.log_inv]
  exact (Real.log_le_sub_one_of_pos (inv_pos.mpr (Z₀_pos hk G s))).trans
    (sub_le_self _ zero_le_one)

theorem ok_T : OK G (T hk G) := by
  refine (ok_Z₀_inv hk G).of_le (T_nonneg hk G) fun s => ?_
  rw [T,div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Z₀_pos hk G s).le) (Z_unit G s).2

theorem ok_Ta (a : Fin k) : OK G (Ta hk G a) :=
  (ok_T hk G).of_le (Ta_nonneg hk G a) (Ta_le_T hk G a)

theorem ok_TG (B : Finset (Fin k)) : OK G (TG hk G B) := OK.sum B (fun a _ => ok_Ta hk G a)

#print axioms ok_TG
end Response.ERLower.Mixed

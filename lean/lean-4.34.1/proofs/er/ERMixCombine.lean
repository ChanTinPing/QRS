module

public import ERMixCombinePoint
@[expose] public section

/-! Poisson version of the entropy decomposition. Only the interior
group retains the full logarithm of the validity likelihood. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
variable (h : Scale k d) (H B I : Finset (Fin k))

theorem ok_cross (a : Fin k) : OK G (crossTerm G h H B a) :=
  (OK.sum (H.erase a) (u:=fun b s => √(Ta h.hk G a s * Ta h.hk G b s))
    (fun b _ => ((ok_Ta h.hk G a).mul (ok_Ta h.hk G b)).sqrt)).add
      ((ok_Ta h.hk G a).mul (ok_TG h.hk G B)).sqrt

theorem cross_read (a : Fin k) :
    E G d (crossTerm G h H B a) =
      (∑ b ∈ H.erase a, E G d (fun s => √(Ta h.hk G a s * Ta h.hk G b s))) +
        E G d (fun s => √(Ta h.hk G a s * TG h.hk G B s)) := by
  have ok (b) (_ : b ∈ H.erase a) : OK G (fun s => √(Ta h.hk G a s * Ta h.hk G b s)) :=
    ((ok_Ta h.hk G a).mul (ok_Ta h.hk G b)).sqrt
  unfold crossTerm
  rw [E_add h.pos.le (OK.sum _ ok) ((ok_Ta h.hk G a).mul (ok_TG h.hk G B)).sqrt,
    E_sum h.pos.le _ ok]

theorem ok_score (a : Fin k) : OK G (fun s => Ta h.hk G a s * log (T h.hk G s)) := by
  refine ((ok_T h.hk G).entropy (T_nonneg h.hk G)).abs.mono fun s => ?_
  rw [entropyMass,abs_mul,abs_mul,abs_of_nonneg (Ta_nonneg h.hk G a s),
    abs_of_nonneg (T_nonneg h.hk G s)]
  exact mul_le_mul_of_nonneg_right (Ta_le_T h.hk G a s) (abs_nonneg _)

theorem combine (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1))
    (hH : ∀ a ∈ H, 1-0.000001 ≤ t G a a) (hd : Disjoint H B) (hi : I = (H ∪ B)ᶜ) :
    E G d (fun s => entropyMass (T h.hk G s)) ≤
      E G d (fun s => entropyMass (TG h.hk G B s)) +
      (∑ a ∈ I, E G d (fun s => Ta h.hk G a s * log (T h.hk G s))) +
      (∑ a ∈ H, E G d (fun s => entropyMass (Ta h.hk G a s))) +
      (I.card:ℝ)/k +
      4 * (10^14 * ((H.card:ℝ)/k) * (1/k + √(((B.card:ℝ)/k)/k)) +
        (1/k)*(∑ a ∈ H, (r G - t G a a)^2)) := by
  have base := (ok_TG h.hk G B).entropy (TG_nonneg h.hk G B)
  have mid (a) (_ : a ∈ I) : OK G (fun s => Ta h.hk G a s * log (T h.hk G s)) :=
    ok_score G h a
  have upper (a) (_ : a ∈ H) : OK G (fun s => entropyMass (Ta h.hk G a s)) :=
    (ok_Ta h.hk G a).entropy (Ta_nonneg h.hk G a)
  have corr (a) (_ : a ∈ H) := ok_cross G h H B a
  have step := E_mono h.pos.le ((ok_T h.hk G).entropy (T_nonneg h.hk G))
    ((((base.add (OK.sum I mid)).add (OK.sum H upper)).add (ok_TG h.hk G I)).add
      ((OK.sum H corr).scale 4)) (split_point G h H B I hd hi)
  rw [E_add h.pos.le (((base.add (OK.sum I mid)).add (OK.sum H upper)).add (ok_TG h.hk G I))
      ((OK.sum H corr).scale 4),
    E_add h.pos.le ((base.add (OK.sum I mid)).add (OK.sum H upper)) (ok_TG h.hk G I),
    E_add h.pos.le (base.add (OK.sum I mid)) (OK.sum H upper),
    E_add h.pos.le base (OK.sum I mid),
    E_sum h.pos.le I mid,E_sum h.pos.le H upper,Low.E_TG G h I,
    E_scale,E_sum h.pos.le H corr] at step
  simp_rw [cross_read G h H B] at step
  exact step.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (cross_sqrt G h H B hw hH hd) (by norm_num)))

#print axioms combine
end Response.ERLower.Mixed

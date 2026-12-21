module

public import ERReverseFlow
public import ERReverseSpread
@[expose] public section

/-! Sum the one-step recursion over all entering symbols and combine
the error factors from the independent bare labels. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe Macro ReportFixed
open scoped Classical

variable {l k n : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)
    (Γ : Channel (Letters hd hk H))

def totalCharge (G : Gauge H.J) :=
  ∑ a, supply hd (baseStars hk H) a * shellCharge hd hk H Γ G a

theorem tags_sum {J : Type} [Fintype J] (k : ℕ) (f g : J → ℝ) :
    (∑ a : Tag J k, f a.1.1 * g a.2.1) = ((k:ℝ)+1)^2 * (∑ x, f x) * ∑ y, g y := by
  simp only [Tag,Half,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_option,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_sum,← sum_mul]
  ring

theorem total_step (fallback : Posterior (Letters hd hk H))
    (hs : Stationary hk H.ν H.U hd H.build) (cal : Calibrated Γ (priorTag hd hk H))
    (fix : Γ.toMeasure = macroUpdate hd (actual hd hk H) (reflectTag hd hk H) fallback Γ)
    (G G' : Gauge H.J) (step : Through H G G') :
    totalCharge hd hk H Γ G ≤ totalCharge hd hk H Γ G' +
      176 * ((k:ℝ)+1)^2 * spread H * shellMean H G := by
  let f (x : H.J) := H.ν.w x * deviation (H.U x)
  let g (y : H.J) := H.ν.w y * shell H G y
  let price (a : Tag H.J k) : Price H.J k l := fun t w =>
    G.read a.2.1 (fun z => nextPrice hd hk H Γ z t w)
  have pay (a : Tag H.J k) : supply hd (baseStars hk H) a * shellCharge hd hk H Γ G a ≤
      incident hd hk H a (price a) + 176 * (f a.1.1 * g a.2.1) := by
    have nf := mul_nonneg (H.ν.nonneg a.1.1) (deviation_range (H.U a.1.1)).1
    have nc := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 176) nf) (H.ν.nonneg a.2.1)
    rw [shellCharge,← G.scale _ _ (supply_nonneg _ _ _)]
    refine (G.mono _ (bare_step hd hk H Γ fallback hs cal fix a)).trans ?_
    refine (G.add _ _ _).trans (add_le_add (incident_gauge hd hk H G a
      (nextPrice hd hk H Γ)) ?_)
    rw [G.scale _ _ nc]
    unfold f g shell
    exact le_of_eq (by ring)
  refine (sum_le_sum (s:=univ) (fun a _ => pay a)).trans ?_
  rw [sum_add_distrib,site_incident,← mul_sum,tags_sum]
  refine add_le_add (flip_mean hd hk H Γ hs G G' step) ?_
  unfold spread shellMean avg f g
  exact le_of_eq (by ring)

#print axioms total_step
end Response.ERLower.WordKernel

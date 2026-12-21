module

public import ERReportHole
@[expose] public section

/-! Convert the two genuine normalized stock discrepancies into the
relative likelihood error of nominating a physical hole. -/
open scoped Classical
open Finset Response.ER Response.ER.Probe
noncomputable section
namespace Response.ERLower.ReportFixed

theorem hole_stock_relative {M H N R p p₀ ηN ηH : ℝ}
    (hM : 0 < M) (hH : 0 < H) (hN : ηN < p₀) (hp : p₀ ≤ p)
    (n : |N / M - p| ≤ ηN) (r : |R / H - p| ≤ ηH) :
    0 < N ∧ |R / N - H / M| ≤ (H / M) * ((ηH + ηN) / (p₀ - ηN)) := by
  have hb : p₀ - ηN ≤ N / M := by
    have hd := (abs_le.mp n).1
    linarith only [hd,hp]
  have hpos : 0 < N / M := (sub_pos.mpr hN).trans_le hb
  have hN' : 0 < N := (div_pos_iff_of_pos_right hM).mp hpos
  refine ⟨hN', ?_⟩
  have e : R / N - H / M = (H / M) * ((R / H - N / M) / (N / M)) := by
    field_simp
  rw [e,abs_mul,abs_of_pos (div_pos hH hM),abs_div,abs_of_pos hpos]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hH.le hM.le)
  have hr : |R / H - N / M| ≤ ηH + ηN :=
    (abs_sub_le (R / H) p (N / M)).trans (add_le_add r (by rwa [abs_sub_comm p]))
  exact (div_le_div_of_nonneg_right hr hpos.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hr) (sub_pos.mpr hN) hb)

variable {X : Type} [Fintype X]

/-- Under a uniform relative stock bound δ<1, the named-hole tilt has a
bound independent of the rarity H/M of any one specified hole. -/
theorem named_tilt_of_relative (q : Probe.Law X) (r f : X → ℝ) {c δ B : ℝ}
    (hc : 0 < c) (hδ : δ < 1) (hr : ∀ x, |r x-c| ≤ c*δ) (hf : ∀ x, |f x| ≤ B) :
    |avg q (fun x => r x * f x) / avg q r - avg q f| ≤ 2 * B * δ/(1-δ) := by
  have hl (x : X) : c*(1-δ) ≤ r x := by
    have e := (abs_le.mp (hr x)).1
    linarith only [e]
  have hl' : c*(1-δ) ≤ avg q r :=
    (avg_const q _).symm.trans_le (Probe.mono q hl)
  have hlp := mul_pos hc (sub_pos.mpr hδ)
  have hr' : 0 < avg q r := hlp.trans_le hl'
  have hB : 0 ≤ B := (Probe.nonneg q (fun x => abs_nonneg (f x))).trans
    ((Probe.mono q hf).trans_eq (avg_const q B))
  have habs : avg q (fun x => |r x-c|) ≤ c*δ :=
    (Probe.mono q hr).trans_eq (avg_const q _)
  refine (normalizedTilt_bound q r f c B hr' hf).trans ?_
  calc
    _ ≤ 2 * B * (c*δ) / avg q r :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by positivity)) hr'.le
    _ ≤ 2 * B * (c*δ) / (c*(1-δ)) :=
      div_le_div_of_nonneg_left (by
        exact mul_nonneg (by positivity) ((Probe.nonneg q (fun x => abs_nonneg (r x-c))).trans habs))
        hlp hl'
    _ = _ := by field_simp

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.hole_stock_relative
#print axioms Response.ERLower.ReportFixed.named_tilt_of_relative

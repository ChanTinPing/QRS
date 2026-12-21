module

public import ERHistoryScore
public import ERPriceSoften
@[expose] public section

/-! It suffices to bound the experiment with positive reference
densities. Continuity then covers every zero-mass posterior. -/
noncomputable section
namespace Response.ERLower.WordKernel
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro ReportFixed Information
open scoped Classical Topology

variable {l k : ℕ} {d : ℝ} (hd : 0 < d) (hk : 2 ≤ k) (H : History l)

variable {n : ℕ}

variable (t : Half H.J k → Letters hd hk H)
    {Γ : Channel (Letters hd hk H)} (K : Reader Γ)
    (hs : Stationary hk H.ν H.U hd H.build)

theorem soften_star (j : Z l) :
    Continuous (fun s => scalarStar hd hk H t (K.soften s) j) := by
  unfold scalarStar raw avg
  apply continuous_finsetSum
  intro i _
  let f (s : UnitInterval) u := Information.bill (K.soften s)
    (Information.observe (direct hd hk H t i) (conditional hk u))
  have hc : Continuous (fun s => ∫ u, f s u ∂ER.joint (H.U ∘ i)) := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ:=ER.joint (H.U ∘ i)) (f:=f)
      (soften_cont K (conditional hk) (word_cont hk) (direct hd hk H t i)) isCompact_univ
  exact continuous_const.mul hc

theorem soften_edge :
    Continuous (fun s => scalarEdge hd hk H t (K.soften s)) := by
  unfold scalarEdge fullEdge avg
  apply continuous_finsetSum
  intro i _
  let f (s : UnitInterval) z := Information.bill (K.soften s)
    (Information.observe (directPair hd hk H t i) (edgeLaw hk z))
  have hc : Continuous (fun s => ∫ z, f s z ∂scalarPair H i) := by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ:=scalarPair H i) (f:=f)
      (soften_cont K (edgeLaw hk) (edgeLaw_cont hk) (directPair hd hk H t i)) isCompact_univ
  exact continuous_const.mul hc

theorem soften_score :
    Continuous (fun s => experimentScore hd hk H t (K.soften s)) := by
  unfold experimentScore avg
  exact (continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_const.mul (soften_star hd hk H t K j))).sub
      (soften_edge hd hk H t K)

theorem score_of_strict {b : ℝ} (bound : ∀ L : Reader Γ, L.strict →
    experimentScore hd hk H t L ≤ b) : experimentScore hd hk H t K ≤ b := by
  have c := (soften_score hd hk H t K).continuousAt (x:=0)
  have : (𝓝[>] (0:UnitInterval)).NeBot :=
    nhdsWithin_Ioi_neBot' ⟨1,show (0:ℝ) < 1 by norm_num⟩ le_rfl
  rw [← K.soften_zero]
  exact le_of_tendsto (c.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0:UnitInterval)) _)
    (eventually_mem_nhdsWithin.mono fun s hs => bound _ (K.soften_strict hs))

#print axioms score_of_strict
end Response.ERLower.WordKernel

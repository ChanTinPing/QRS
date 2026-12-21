module

public import TrueFourCycleIndependentOffShortActualReleaseDepth
public import BookJointSurvivalGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Exact live incidence balance, on the literal available pool.
It is valid at a fixed actual host, without replacing the pool
by an independent random graph or changing the accepted index. -/
theorem off_short_release_live_incidence
    (T : Finset Offer) (G : Graph) :
    (∑ e∈G.toFinset,((edgeHitChoices (liveProposals T G) e).card:ℝ)) =
      3*((liveProposals T G).card:ℝ) := by
  let L := liveProposals T G
  have hEdge (e : Edge) :
      ((edgeHitChoices L e).card:ℝ)=∑ τ∈L,if e∈faceEdges τ then (1:ℝ) else 0 := by
    rw [←Finset.sum_filter]
    simp [edgeHitChoices,mem_faceEdges]
  change (∑ e∈G.toFinset,((edgeHitChoices L e).card:ℝ)) = 3*(L.card:ℝ)
  simp_rw [hEdge]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _τ∈L,(3:ℝ) := by
      apply Finset.sum_congr rfl
      intro τ hτ
      have hL : Eligible G τ := (Finset.mem_filter.mp hτ).2
      have hs : faceEdges τ⊆G.toFinset := by
        intro e he
        exact List.mem_toFinset.mpr (eligible_iff_edges.mp hL e (mem_faceEdges.mp he))
      rw [←Finset.sum_filter]
      have hs' : G.toFinset.filter (fun e=>e∈faceEdges τ)=faceEdges τ := by
        ext e
        exact ⟨(fun h=>(Finset.mem_filter.mp h).2),
          (fun h=>Finset.mem_filter.mpr ⟨hs h,h⟩)⟩
      rw [hs']
      simp [faceEdges_card]
    _ = _ := by simp [L,mul_comm]

theorem off_short_release_live_lower
    (T : Finset Offer) (G : Graph) (m h : ℝ)
    (hM : (G.toFinset.card:ℝ)=m)
    (hDeg : ∀ e∈G.toFinset,h/2≤((edgeHitChoices (liveProposals T G) e).card:ℝ)) :
    m*h/6≤((liveProposals T G).card:ℝ) := by
  have hs : (∑ _e∈G.toFinset,h/2)≤
      ∑ e∈G.toFinset,((edgeHitChoices (liveProposals T G) e).card:ℝ) :=
    Finset.sum_le_sum hDeg
  rw [off_short_release_live_incidence T G,Finset.sum_const,nsmul_eq_mul,hM] at hs
  linarith

/-- The actual fixed gradient multiplier can use this deterministic
live triangle floor on the same deep wheel guard. Its m is the
literal accepted-step mass, not a nominal expected edge count. -/
theorem off_short_release_deep_guard_live_lower :
    ∀ᶠ N : ℕ in Filter.atTop,∀ i G,offDeepWheelGood N i G →
      wheelCutMass (lowerCommonM₀ N) i*wheelCutDensity N (lowerCommonM₀ N) i/6 ≤
        ((liveProposals (physicalCompleteOffers N) G).card:ℝ) := by
  have hA : 0<offDeepA := by norm_num [offDeepA]
  have hCast : Filter.Tendsto (fun n : ℕ=>(n:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hRate := (tendsto_rpow_neg_atTop hA).comp hCast
  filter_upwards [hRate.eventually_le_const (show (0:ℝ)<1/2 by norm_num)] with N hδ
  intro i G hg
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  have hG : portableLiveRowGuard offDeepEta N ((N:ℝ)^(-offDeepA)) i G := hg.1.1
  have hM := (physicalCompleteStateOK_realMass hG.2.1).symm
  apply off_short_release_live_lower (physicalCompleteOffers N) G
    (wheelCutMass (lowerCommonM₀ N) i) h hM
  intro e he
  have he' := (abs_le.mp (hG.2.2 e he)).1
  have hD : 0≤h := by unfold h wheelCutDensity; positivity
  change (N:ℝ)^(-offDeepA) ≤ 1/2 at hδ
  change -((N:ℝ)^(-offDeepA)*h) ≤
    ((edgeHitChoices (liveProposals (physicalCompleteOffers N) G) e).card:ℝ)-h at he'
  have hc := mul_le_mul_of_nonneg_right hδ hD
  linarith only [hc,he']

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

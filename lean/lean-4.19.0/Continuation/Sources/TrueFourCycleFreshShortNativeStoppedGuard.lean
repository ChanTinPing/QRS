module

public import TrueFourCycleFreshShortStoppedSeedCharge
public import TrueFourCycleIndependentOffSameCutStoppedGate
public import BookJointSurvivalCanonicalGuard
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalDegreeAdaptive
open Finset JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical
noncomputable section

theorem off_fresh_trackingWedges_is_literal (T : Finset Offer) (G : Graph) (e : Edge) :
    trackingWedges T G e=edgeHitChoices (liveProposals T G) e := by
  ext v
  simp only [trackingWedges,edgeHitChoices,liveProposals,Finset.mem_filter]
  tauto

/-- True accepted graph mass and live codegrees on each state of the
existing same-cut gate.  This uses the loose polynomial row width only
for stopped positive seed charges, not for the signed error precision. -/
theorem off_fresh_short_native_stopped_rows (N i : ℕ) (G : Graph)
    (hG : offDeepWheelGood N i G)
    (hm₀ : 0<lowerCommonM₀ N)
    (hm : 0<lowerCommonM₀ N-3*(actualCut offDeepEta N:ℝ)) :
    let m₀ := lowerCommonM₀ N
    let δ := (N:ℝ)^(-offDeepA)
    let K := (N:ℝ)/m₀^2
    G.Nodup ∧ (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
      (∀ e∈G,e.1<e.2) ∧
      (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤
         ((trackingWedges (physicalCompleteOffers N) G e).card:ℝ) ∧
       ((trackingWedges (physicalCompleteOffers N) G e).card:ℝ)≤
         (1+δ)*(K*(m₀-3*(i:ℝ))^2)) := by
  intro m₀ δ K
  have hRows := hG.1.1
  obtain ⟨hND,hCard,hLabel⟩ := complete_accepted_geometry hRows.2.1
  have hi : i≤actualCut offDeepEta N := hRows.1
  have hr : (i:ℝ)≤(actualCut offDeepEta N:ℝ) := by exact_mod_cast hi
  have hp : 0<(G.toFinset.card:ℝ) := by rw [hCard]; linarith
  have hNon : G.toFinset.Nonempty := Finset.card_pos.mp (by exact_mod_cast hp)
  have hEq : wheelCutDensity N (lowerCommonM₀ N) i=K*(m₀-3*(i:ℝ))^2 := by
    unfold wheelCutDensity wheelCutMass K m₀
    field_simp [hm₀.ne']
  refine ⟨hND,hCard,hNon,fun e he=>(hLabel e he).1,?_⟩
  intro e he
  have hAbs := hRows.2.2 e (List.mem_toFinset.mpr he)
  rw [←off_fresh_trackingWedges_is_literal,hEq,abs_le] at hAbs
  constructor <;> nlinarith only [hAbs.1,hAbs.2]

/-- At every actual horizon up to the common cut, the original
accepted process gives the fixed wheel's seed price with physical p. -/
theorem off_fresh_short_native_stopped_wheel_seed
    (N i M k : ℕ) (hN : 12≤N) (hi : i≤actualCut offDeepEta N)
    (W : Finset Edge) (hW : bflMomentSeedValid (Finset.range N) W)
    (hCard : W.card=2*k) (hM : 2*k≤M) :
    let m₀ := lowerCommonM₀ N
    let m := m₀-3*(i:ℝ)
    let δ := (N:ℝ)^(-offDeepA)
    let K := (N:ℝ)/m₀^2
    let ε := 2*δ*(Real.log m₀-Real.log m)+(M:ℝ)/(K*m^2)+3/m
    guardedSeedSurvival (physicalCompleteOffers N) W (offDeepWheelGood N) i 0
      (physicalCompleteGraph N) ≤ Real.exp ((M:ℝ)*ε)*(m/m₀)^(2*k) := by
  intro m₀ m δ K ε
  obtain ⟨hEdge,_,_⟩ := integer_cut_log_and_edges (n:=N) (eta:=offDeepEta)
    (by norm_num [offDeepEta]) (by norm_num [offDeepEta]) hN
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hmH : 0<lowerCommonM₀ N-3*(actualCut offDeepEta N:ℝ) :=
    (Real.rpow_pos_of_pos hN0 _).trans_le (by
      simpa only [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose] using hEdge)
  have hm₀ : 0 < m₀ := by
    dsimp [m₀]
    linarith only [hmH,Nat.cast_nonneg (α:=ℝ) (actualCut offDeepEta N)]
  have hIR : (i:ℝ)≤(actualCut offDeepEta N:ℝ) := by exact_mod_cast hi
  have hm : 0 < m := by
    dsimp [m,m₀]; linarith only [hmH,hIR]
  have hδ : 0≤δ := Real.rpow_nonneg hN0.le _
  have hK : 0<K := div_pos hN0 (pow_pos hm₀ _)
  have hh := guarded_union_spread_uniform_size (physicalCompleteOffers N) (Finset.range N)
    (offDeepWheelGood N) (physicalCompleteGraph N) m₀ δ K i M hm hδ hK
    (fun j g hg=>off_fresh_short_native_stopped_rows N j g hg hm₀ hmH)
    W (hCard.trans_le hM) hW
  simpa only [hCard] using hh

end
end JSP960.TrueFourCycle

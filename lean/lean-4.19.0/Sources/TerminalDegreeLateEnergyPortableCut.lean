module

public import TerminalDegreeLateEnergyPrefixTail
public import BookPrivateCavitySameMStaticTrueDegreeNativeBands
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset Filter Topology CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation PrefixCompletion GlobalRankLaw Catalog FirstMoment IntegerCut JointRankLaw RankPermutation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

private theorem portable_late_degree_real_congr {n : ℕ} {G H : SimpleGraph (Fin n)}
    [dg : DecidableRel G.Adj] [dh : DecidableRel H.Adj] (h : G=H) (v : Fin n) :
    @degreeReal _ _ G dg v=@degreeReal _ _ H dh v := by
  subst H
  have hI : dg=dh := Subsingleton.elim _ _
  rw [hI]

private theorem portable_late_degree_terminal_eq_ranks (n H : ℕ) (t : ℝ) :
    let T := physicalCompleteOffers n
    let g := physicalCompleteGraph n
    prob (nativeRankSampleLaw n) (fun r=>decide (t<nativeActualTerminalEnergy n r))=
      prob (mixedLaw T H g) (fun w=>decide (t<terminalVectorEnergy
        (lateDegreeActual n (suffixTerminal T (host g w.1) w.2)))) := by
  intro T g
  rw [mixed_terminal_probability_eq_one_rank T H g (completeInitial_nodup n)
    (fun G=>decide (t<terminalVectorEnergy (lateDegreeActual n G))) (Fintype.equivFin (OfferType T.toList)).symm]
  change prob (nativeRankSampleLaw n) _=prob (nativeRankSampleLaw n) _
  apply congrArg (prob (nativeRankSampleLaw n))
  funext r
  rw [terminal_energy_real_host]
  apply congrArg (fun f=>decide (t<terminalVectorEnergy f))
  funext v
  exact (portable_late_degree_real_congr (degree_energy_terminal_host_eq n r) v).trans
    (late_degree_actual_eq_literal n _ v).symm

set_option maxHeartbeats 1200000 in
theorem native_actual_terminal_degree_energy_portable_cut
    (n H : ℕ) (hn : 0<n) (base : Offer) (q C E t : ℝ) (hC : 0≤C) (ht : 0<t)
    (good : ℕ→Graph→Prop)
    (hLate : ∀ G,good H G →
      PrefixMixture.mean (suffixLaw (physicalCompleteOffers n) G)
        (fun w=>∑ v,(lateDegreeActual n (suffixTerminal (physicalCompleteOffers n) G w) v-
          lateDegreePredictor n G (lateDegreeRootPay n base G) v)^2)≤
            C+3*lateDegreeAllWedgeRisk q n G)
    (hRisk : prefixValue (physicalCompleteOffers n) good (lateDegreeAllWedgeRisk q n)
        H 0 (physicalCompleteGraph n)≤E) :
    let T := physicalCompleteOffers n
    let g := physicalCompleteGraph n
    let P := prefixLaw T H g
    prob (nativeRankSampleLaw n) (fun r=>decide (t<nativeActualTerminalEnergy n r))≤
      prob P (fun w=>decide (¬traceGood good 0 g w))+
      prob P (fun w=>decide (traceGood good 0 g w ∧ t/4<
        terminalVectorEnergy (lateDegreePredictor n (host g w) (lateDegreeRootPay n base (host g w)))))+
      4/t*(C+3*E) := by
  intro T g P
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let Q (G : Graph) := lateDegreePredictor n G (lateDegreeRootPay n base G)
  let B (G : Graph) := C+3*lateDegreeAllWedgeRisk q n G
  rw [portable_late_degree_terminal_eq_ranks n H t]
  have hTail := terminal_late_prefix_predictor_tail T H g good (lateDegreeActual n) Q B t ht hLate
  dsimp only at hTail
  have hB := (late_degree_prefix_const_add_scale T good (lateDegreeAllWedgeRisk q n) H g C 3 hC).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hRisk (by norm_num)) C)
  exact hTail.trans (add_le_add_right (mul_le_mul_of_nonneg_left hB (by positivity)) _)

theorem late_degree_sameM_thinner_exponents :
    let η : ℝ := 1/100000000000000000
    let δ : ℝ := 1/1000000000000000
    0<η ∧ 57*η<δ ∧ δ<degreeEnergySpectralExponent ∧ 1/(100000000000000000:ℝ)≤η := by
  norm_num [degreeEnergySpectralExponent,forestTerminalHoleBeta,t4SingleRateExponent,t4FixedRateA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]

#print axioms native_actual_terminal_degree_energy_portable_cut
#print axioms late_degree_sameM_thinner_exponents
end
end JSP960.TerminalDegreeAdaptive

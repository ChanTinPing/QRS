module

public import TerminalDegreeLateEnergyPortableCompare
public import TerminalDegreeLateEnergyPortableError
public import TerminalDegreeLateEnergyPortableWheel
public import TerminalDegreeLateEnergyPrefixTail
public import BookPrivateCavitySameMStaticTrueDegreeNativeBands
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset Filter Topology CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation PrefixCompletion GlobalRankLaw Catalog FirstMoment IntegerCut OffPathEnvelope WitnessMass PairScore SpreadFromGuard JointRankLaw RankPermutation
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
theorem native_actual_terminal_degree_energy_portable_risk_family
    (n H : ℕ) (hn : 0<n) (base : Offer) (C E t : ℝ) (hC : 0≤C) (ht : 0<t)
    (good : ℕ→Graph→Prop) (risk : Graph→ℝ)
    (hLate : ∀ G,good H G →
      PrefixMixture.mean (suffixLaw (physicalCompleteOffers n) G)
        (fun w=>∑ v,(lateDegreeActual n (suffixTerminal (physicalCompleteOffers n) G w) v-
          lateDegreePredictor n G (lateDegreeRootPay n base G) v)^2)≤
            C+3*risk G)
    (hRisk : prefixValue (physicalCompleteOffers n) good risk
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
  let B (G : Graph) := C+3*risk G
  rw [portable_late_degree_terminal_eq_ranks n H t]
  have hTail := terminal_late_prefix_predictor_tail T H g good (lateDegreeActual n) Q B t ht hLate
  dsimp only at hTail
  have hB := (late_degree_prefix_const_add_scale T good risk H g C 3 hC).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hRisk (by norm_num)) C)
  exact hTail.trans (add_le_add_right (mul_le_mul_of_nonneg_left hB (by positivity)) _)

theorem late_degree_portable_wedge_risk_nonneg (η q : ℝ) (n : ℕ) (G : Graph) (v y z : Fin n) :
    0≤lateDegreePortableWedgeRisk η q n G v y z := by
  by_cases hh : y=z
  · simp [lateDegreePortableWedgeRisk,hh]
  · unfold lateDegreePortableWedgeRisk lateDegreePortableTemplateRisk
    rw [ite_eq_right hh]
    unfold t4Risk
    apply sum_nonneg
    intro r _
    apply sum_nonneg
    intro s _
    have hD : 0≤actualCodegreeTarget η n := by
      unfold actualCodegreeTarget
      positivity
    have hScale := OffPathEnvelope.scale_pos hD
    have hTime : 0≤timeBudget (actualCodegreeTarget η n) := by
      unfold timeBudget
      exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    apply add_nonneg
    · apply add_nonneg
      · unfold pay
        split
        · exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (coeff_nonneg (by positivity) _))
        · exact le_rfl
      · split <;> norm_num
    · unfold t4ShortScore
      apply sum_nonneg
      intro a _
      apply sum_nonneg
      intro b _
      apply sum_nonneg
      intro c _
      apply sum_nonneg
      intro code _
      split
      · unfold clockCoef
        positivity
      · exact le_rfl

#print axioms native_actual_terminal_degree_energy_portable_risk_family
end
end JSP960.TerminalDegreeAdaptive

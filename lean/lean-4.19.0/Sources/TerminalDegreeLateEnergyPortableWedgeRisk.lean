module

public import TerminalDegreeLateEnergyWedgeRisk
public import TerminalDegreeLateEnergyPortableRisk
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Finset Filter CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation GlobalRankLaw Catalog IntegerCut WitnessMass PairScore SpreadFromGuard
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section


def lateDegreePortableWedgeRisk (η q : ℝ) (n : ℕ) (G : Graph) (v y z : Fin n) :=
  if y=z then 0 else lateDegreePortableTemplateRisk η q n
    (lateDegreeWedgeSeed v y z) (lateDegreeWedgeLabels v y z) G

def lateDegreePortableAllWedgeRisk (η q : ℝ) (n : ℕ) (G : Graph) :=
  ∑ v : Fin n,∑ y : Fin n,∑ z : Fin n,lateDegreePortableWedgeRisk η q n G v y z

theorem late_degree_portable_annealed_wedge_risk {η a : ℝ} (hη : 0<η) (hη1 : η≤1/2)
    (ha : 0<a) (q : ℝ) (hq : 0≤q) (Gd : ℕ→ℕ→Graph→Prop)
    (hGood : ∀ n i G, Gd n i G →
      i≤actualCut η n ∧ CompleteAcceptedAt n i G ∧
      ∀ e∈G.toFinset,
        |((edgeHitChoices (liveProposals (physicalCompleteOffers n) G) e).card:ℝ)-
          wheelCutDensity n (lowerCommonM₀ n) i|≤
        (n:ℝ)^(-a)*wheelCutDensity n (lowerCommonM₀ n) i) :
    ∀ᶠ n : ℕ in atTop,
      prefixValue (physicalCompleteOffers n) (Gd n) (lateDegreePortableAllWedgeRisk η q n)
        (actualCut η n) 0 (physicalCompleteGraph n) ≤ (n:ℝ)^3*lateDegreePortableError η a q 2 3 n := by
  filter_upwards [late_degree_portable_single_template_risk hη hη1 ha q hq 2 3 Gd hGood,
    eventually_ge_atTop (12:ℕ)] with n hRisk hn
  let T := physicalCompleteOffers n
  let H := actualCut η n
  let g := physicalCompleteGraph n
  let good := Gd n
  have hErr : 0≤lateDegreePortableError η a q 2 3 n := by
    have hCorr := integer_cut_polynomial_corridor hη.le hη1 hn
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hp : 0≤actualFraction η n := (Real.rpow_pos_of_pos hn0 _).le.trans hCorr.1
    have hD : 0≤actualCodegreeTarget η n := (Real.rpow_pos_of_pos hn0 _).le.trans hCorr.2.2.1
    have hScale : 0≤OffPathEnvelope.scale (actualCodegreeTarget η n) := (OffPathEnvelope.scale_pos hD).le
    unfold lateDegreePortableError lateDegreePortableSpread uniformSpreadMultiplier
    positivity
  have hOne (v y z : Fin n) :
      prefixValue T good (fun G=>lateDegreePortableWedgeRisk η q n G v y z) H 0 g≤lateDegreePortableError η a q 2 3 n := by
    by_cases h : y=z
    · have hC : prefixValue T good (fun G=>lateDegreePortableWedgeRisk η q n G v y z) H 0 g=0 := by
        rw [prefixValue_eq_mixed_expectation]
        unfold PrefixMixture.mean
        simp [lateDegreePortableWedgeRisk,h]
      rw [hC]
      exact hErr
    · dsimp only [lateDegreePortableWedgeRisk]
      simp only [ite_eq_right h]
      exact hRisk _ (late_degree_wedge_card v y z h) _
  unfold lateDegreePortableAllWedgeRisk
  rw [prefix_sum]
  simp_rw [prefix_sum]
  refine (sum_le_sum (fun v _=>sum_le_sum (fun y _=>sum_le_sum (fun z _=>hOne v y z)))).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

#print axioms late_degree_portable_annealed_wedge_risk
end
end JSP960.TerminalDegreeAdaptive

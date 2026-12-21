module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshGraftOne
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

/-- Actual complete fresh row on the fixed ordered pair, before
replacing the number of admitted names by the common h. -/
def offShortActualCompleteFreshTipRow (T : Finset Offer) (e : Edge)
    (W V : DegreeGateWord) (x y : ℕ) : Finset DegreeGateHostMarkedObject :=
  ((offFreshIncidentOffers T x y).filter (fun τ=>
    degreeGateThird (canonicalEdge x y) τ∉offNativePairFootprint e W V)).map
    ⟨fun τ=>(e,(W,V),τ),fun _ _ h=>congrArg Prod.snd (congrArg Prod.snd h)⟩

/-- Once the literal complete row is identified as native fresh,
its signed main term is exactly h copies of one common coefficient.
The two errors are charged on the same host before any averaging. -/
theorem off_short_actual_fresh_complete_row_price (L : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      let J := offShortReleaseCutoff L N
      let η := offShortReleaseRelativeEta N i
      ∃ D : ℕ,∀ d≥D+J+1,∀ a b k : ℕ,k+1+a+b≤J →
      ∀ G,offShortReleaseGood N i G→∀ dial∈Icc (0:ℝ) 1,
      ∀ (base : Offer) (shared : Bool) (B : ℕ)
        (e : Edge) (W V : DegreeGateWord) (x y : ℕ) (ζ : ℝ),
      let T := liveProposals (physicalCompleteOffers N) G
      let U := offNativePairFootprint e W V
      let A := offShortActualCompleteFreshTipRow T e W V x y
      let M := degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1
      |((offFreshIncidentOffers T x y).card:ℝ)-h|≤ζ*h →
      A⊆offShortActualFreshSelected N d k a b L B G base shared →
      |(∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 dial z)-
        h*((-1:ℝ)^(k+1+a+b)*M)|≤
        ((A.card:ℝ)*η+ζ*h+(U.card:ℝ))*M := by
  filter_upwards [off_short_actual_fresh_relative_cell L,eventually_ge_atTop (12:ℕ)] with N hN hN12
  intro i hi h J η
  obtain ⟨D,hD⟩ := hN i hi
  refine ⟨D,?_⟩
  intro d hd a b k hk G hg dial hb base shared B e W V x y ζ T U A M hRow hSub
  have hRel := hD d hd a b k hk G hg dial hb base shared B A hSub
  have hCnt : |(A.card:ℝ)-h|≤ζ*h+(U.card:ℝ) := by
    unfold A offShortActualCompleteFreshTipRow
    rw [Finset.card_map]
    exact off_short_actual_fresh_row_relative T x y U h ζ hRow
  let sign : ℝ := (-1:ℝ)^(k+1+a+b)
  have hSign : |sign|=1 := by unfold sign; simp
  have hM : 0≤M := by
    have hi' : i≤actualCut offDeepEta N := by
      norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hi ⊢
      exact hi
    have hLow := (wheel_integerCut_corridor hN12 (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi').2.2.1
    have hNN : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hh : 0<h := (Real.rpow_pos_of_pos hNN _).trans_le hLow
    exact mul_nonneg (by unfold degreeGateModelQ; positivity) (degree_gate_fork_mass_pos h hh a b (k+1))
  let s := ∑ z∈A,degreeGateNativeMarkedCoefficient N d G 1 dial z
  change |s-h*(sign*M)|≤_
  calc
    _ = |(s-(A.card:ℝ)*(sign*M))+(((A.card:ℝ)-h)*(sign*M))| := by ring_nf
    _ ≤ |s-(A.card:ℝ)*(sign*M)|+|((A.card:ℝ)-h)*(sign*M)| := abs_add_le _ _
    _ ≤ (A.card:ℝ)*(η*M)+(ζ*h+(U.card:ℝ))*M := by
      apply add_le_add hRel
      rw [abs_mul,abs_mul,hSign,abs_of_nonneg hM,one_mul]
      exact mul_le_mul_of_nonneg_right hCnt hM
    _ = _ := by ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

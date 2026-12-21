module

public import TrueFourCycleLongInjectiveActualMiddleContinuous
public import BookPrivateCavityBFLActualDegree
public import BookSingleSurvivalPrefixMixture
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Interval
noncomputable section

/-- The graph at a deterministic stage of the actual accepted trace.
The first state and every successor are the literal trace states. -/
def longInjectiveAcceptedHostAt : {H : ℕ}→Graph→PrefixTrace H→ℕ→Graph
  | 0,G,_,_ => G
  | _+1,G,_,0 => G
  | _+1,G,z,i+1 => longInjectiveAcceptedHostAt (advance G z.1) z.2 i

theorem longInjective_accepted_stage_good (good : ℕ→Graph→Prop) {H : ℕ}
    (j : ℕ) (G : Graph) (z : PrefixTrace H) (hz : traceGood good j G z)
    (i : ℕ) (hi : i≤H) : good (j+i) (longInjectiveAcceptedHostAt G z i) := by
  induction H generalizing j G i with
  | zero =>
    have h0 : i=0 := by omega
    subst i
    exact hz
  | succ H ih =>
    cases i with
    | zero => exact hz.1
    | succ i =>
      change good (j+(i+1)) (longInjectiveAcceptedHostAt (advance G z.1) z.2 i)
      rw [show j+(i+1)=j+1+i by omega]
      exact ih (j+1) (advance G z.1) z.2 hz.2.2 i (by omega)

structure LongInjectiveMiddleBandAt (n i q : ℕ) (G : Graph) (grad : Edge→ℝ) where
  D : ℕ
  δ : ℝ
  ρ : ℝ
  hLower : 1≤sharedBFLD n i
  hUpper : sharedBFLD n i≤(n:ℝ)
  hD : (D:ℝ)≤3*sharedBFLD n i
  hδ₀ : 0≤δ
  hδ₁ : δ≤1/2
  hρ₀ : 0≤ρ
  hρ₁ : 2*ρ≤1
  hLive : (liveProposals (physicalCompleteOffers n) G).Nonempty
  hGrad : ∀ e∈G,|grad e|≤(n:ℝ)
  hRows : ∀ f p,(degreeGateFirstOffers (liveProposals (physicalCompleteOffers n) G) f p).card≤D
  hRegular :
    let T := liveProposals (physicalCompleteOffers n) G
    ∀ (dial : ℝ≥0∞) [Fact (dial≤1)],∀ (t : CutFace T) (j : ℕ),j≥q→
      ∀ (f : CutEdge G) (Z : Finset Offer),Z.card≤3→∀ s∈Set.Icc (0:ℝ) 1,
      |(∏ b∈((degreeGateEdgeCatalog T).offers f.1)\Z,
        (1-((degreeGateEdgeCatalog T).gatedRegularHit (degreeGateFixedTypeClock t.1 dial)
          j f.1 b s).toReal))-degreeGateModelQ (sharedBFLD n i) s|≤
        δ*degreeGateModelQ (sharedBFLD n i) s
  hNamed :
    let T := liveProposals (physicalCompleteOffers n) G
    let hw : ∀ t∈T,Eligible G t := fun _ ht=>(mem_filter.mp ht).2
    ∀ (dial : ℝ≥0∞) [Fact (dial≤1)],∀ (t : CutFace T) (j : ℕ),j≥q→
      ∀ (f : CutEdge G) (b : CutFace T),b∈(physicalCatalog G T hw).offers f→
      ∀ s∈Set.Icc (0:ℝ) 1,
        ((degreeGateEdgeCatalog T).gatedRegularHit (degreeGateFixedTypeClock t.1 dial)
          j f.1 b.1 s).toReal≤ρ

def longInjectiveAcceptedMiddleIntegral
    (n : ℕ) (z : PrefixTrace (lowerCommonSteps n))
    (d q : ℕ→ℕ) (K : ℝ) (Select : ℕ→Graph→DegreeGateHostMarkedObject→Prop)
    (grad : ℕ→Graph→Edge→ℝ) : ℝ :=
  ∑ i∈range (lowerCommonSteps n), ∫ b in (0:ℝ)..1,
    let G := longInjectiveAcceptedHostAt (physicalCompleteGraph n) z i
    (1-b)*longInjectiveActualMiddleScore n (d i) (q i) (longInjectiveMiddleLogCut n K)
      G (Select i G) (grad i G) b

theorem longInjective_actual_shared_steps_le_square (n : ℕ) (hn : 12≤n) :
    lowerCommonSteps n≤n^2 := by
  have hMass := (integer_cut_log_and_edges
    (show 0≤(1/10000000000:ℝ) by norm_num)
    (show (1/10000000000:ℝ)≤1/2 by norm_num) hn).1
  change (n:ℝ)^(1/2:ℝ)≤(n.choose 2:ℝ)-3*(lowerCommonSteps n:ℝ) at hMass
  have hNon := Real.rpow_nonneg (show (0:ℝ)≤n by positivity) (1/2:ℝ)
  have hChoose : (n.choose 2:ℝ)≤(n:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow n 2
  have hs : (0:ℝ)≤(lowerCommonSteps n:ℝ) := by positivity
  have H : (lowerCommonSteps n:ℝ)≤(n:ℝ)^2 := by linarith only [hMass,hNon,hChoose,hs]
  exact_mod_cast H

/-- Deterministic middle contribution on the actual stopped prefix.
The per-type finite raw bands may be obtained once on the whole
finite host class. The two sums and original dial are not replaced by
independent graph distributions. -/
theorem longInjective_accepted_middle_tail
    (n : ℕ) (hn : 12≤n) (z : PrefixTrace (lowerCommonSteps n))
    (d q : ℕ→ℕ) (K : ℝ) (Select : ℕ→Graph→DegreeGateHostMarkedObject→Prop)
    (grad : ℕ→Graph→Edge→ℝ)
    (hg : traceGood (fun i G => Nonempty (LongInjectiveMiddleBandAt n i (q i) G (grad i G)))
      0 (physicalCompleteGraph n) z) :
    |longInjectiveAcceptedMiddleIntegral n z d q K Select grad|≤
      (972*Real.exp 1)*(n:ℝ)^(7-K) := by
  let x := (n:ℝ)
  let P := (972*Real.exp 1)*x^(5-K)
  let F (i : ℕ) (b : ℝ) : ℝ :=
    let G := longInjectiveAcceptedHostAt (physicalCompleteGraph n) z i
    (1-b)*longInjectiveActualMiddleScore n (d i) (q i) (longInjectiveMiddleLogCut n K)
      G (Select i G) (grad i G) b
  have hx : 0<x := by unfold x; exact_mod_cast (show 0<n by omega)
  have hP : 0≤P := by unfold P;positivity
  have hInt (i : ℕ) : IntervalIntegrable (F i) volume 0 1 := by
    let G := longInjectiveAcceptedHostAt (physicalCompleteGraph n) z i
    have hC : Continuous (F i) :=
      (continuous_const.sub continuous_id).mul
        (longInjective_actual_middle_score_continuous n (d i) (q i) _ G _ _)
    exact hC.intervalIntegrable _ _
  have hPoint (i : ℕ) (hi : i<lowerCommonSteps n) (b : ℝ) (hb : b∈Set.Icc 0 1) :
      |F i b|≤P := by
    let G := longInjectiveAcceptedHostAt (physicalCompleteGraph n) z i
    have H := longInjective_accepted_stage_good _ 0 _ z hg i hi.le
    rw [zero_add] at H
    obtain ⟨D⟩ := H
    let a := ENNReal.ofReal b
    have ha : a.toReal=b := ENNReal.toReal_ofReal hb.1
    letI : Fact (a≤1) := ⟨by simpa [a] using ENNReal.ofReal_le_ofReal hb.2⟩
    have hStep := longInjective_actual_middle_step_bound n (d i) (q i) D.D (by omega)
      G (sharedBFLD n i) K D.δ D.ρ (Select i G) (grad i G) a
      D.hLower D.hUpper D.hD D.hδ₀ D.hδ₁ D.hρ₀ D.hρ₁ D.hLive D.hGrad D.hRows
      (D.hRegular a) (D.hNamed a)
    change |(1-b)*longInjectiveActualMiddleScore n (d i) (q i)
      (longInjectiveMiddleLogCut n K) G (Select i G) (grad i G) b|≤P
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.2)]
    rw [ha] at hStep
    exact (mul_le_mul_of_nonneg_left hStep (sub_nonneg.mpr hb.2)).trans
      (mul_le_of_le_one_left hP (by linarith only [hb.1]))
  change |∑ i∈range (lowerCommonSteps n),∫ b in (0:ℝ)..1,F i b|≤_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i∈range (lowerCommonSteps n),P := by
      refine sum_le_sum fun i hi => (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      have HH := intervalIntegral.integral_mono_on zero_le_one (hInt i).abs
        (intervalIntegrable_const (c:=P)) (fun b hb=>hPoint i (mem_range.mp hi) b hb)
      simpa using HH
    _ = (lowerCommonSteps n:ℝ)*P := by simp
    _ ≤ x^2*P := mul_le_mul_of_nonneg_right (by
      unfold x
      exact_mod_cast longInjective_actual_shared_steps_le_square n hn) hP
    _ = _ := by
      unfold P
      rw [←Real.rpow_two x]
      calc
        _ = (972*Real.exp 1)*(x^(2:ℝ)*x^(5-K)) := by ring
        _ = _ := by rw [←Real.rpow_add hx]; congr 2; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

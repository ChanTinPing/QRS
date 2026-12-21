module

public import TrueFourCycleLongInjectiveActualDeepStep
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter MeasureTheory Set JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators ENNReal Interval
noncomputable section

/-- Choose a common actual deepest-layer cutoff before observing the
literal host, root, true type, dial, or arbitrary retained selector. -/
theorem longInjective_actual_deep_uniform_subgraphs
    (n q : ℕ) (base : Offer) (ε : ℝ) (hε : 0<ε) :
    ∃ D,∀ (G : Graph),G.Sublist (physicalCompleteGraph n) →
      ∀ e∈G,∀ τ∈physicalCompleteOffers n,∀ d≥D,∀ (a : ℝ≥0∞) [Fact (a≤1)],
        ∀ Select : DegreeGateHostMarkedObject→Prop,
          |longInjectivePhysicalSelectedDeep n d q G e τ Select a.toReal|≤ε := by
  let V := (physicalCompleteGraph n).sublists.toFinset
  let Q (G : V) := G.val.toFinset
  -- Only actual true seam types are required by application. Using
  -- the full finite physical type roster here simplifies the choice.
  let R := physicalCompleteOffers n
  have bounds (G : V) (e : Q G) (τ : R) :
      ∃ D,∀ d≥D,∀ (a : ℝ≥0∞) [Fact (a≤1)],
        ∀ Select : DegreeGateHostMarkedObject→Prop,
          |longInjectivePhysicalSelectedDeep n d q G.val e.val τ.val Select a.toReal|≤ε := by
    have hG := List.mem_sublists.mp (List.mem_toFinset.mp G.property)
    have he := List.mem_toFinset.mp e.property
    exact longInjective_actual_deep_choose_depth n q G.val e.val he
      (physicalCompleteGraph_labels n (hG.subset he)).1.le base τ.val ε hε
  let f (G : V) (e : Q G) (τ : R) := Classical.choose (bounds G e τ)
  let D := Finset.univ.sup (fun G : V=>Finset.univ.sup (fun e : Q G=>Finset.univ.sup (f G e)))
  refine ⟨D,?_⟩
  intro G hG e he τ hτ d hd a ha Select
  let g : V := ⟨G,List.mem_toFinset.mpr (List.mem_sublists.mpr hG)⟩
  let fE : Q g := ⟨e,List.mem_toFinset.mpr he⟩
  let t : R := ⟨τ,hτ⟩
  have h₁ : f g fE t≤Finset.univ.sup (f g fE) := Finset.le_sup (Finset.mem_univ t)
  have h₂ : Finset.univ.sup (f g fE)≤Finset.univ.sup (fun e : Q g=>Finset.univ.sup (f g e)) :=
      Finset.le_sup (f:=fun e : Q g=>Finset.univ.sup (f g e)) (Finset.mem_univ fE)
  have h₃ : Finset.univ.sup (fun e : Q g=>Finset.univ.sup (f g e))≤D :=
      Finset.le_sup (f:=fun G : V=>Finset.univ.sup (fun e : Q G=>Finset.univ.sup (f G e))) (Finset.mem_univ g)
  exact Classical.choose_spec (bounds g fE t) d (h₁.trans (h₂.trans (h₃.trans hd))) a Select


def longInjectiveAcceptedDeepIntegral
    (n : ℕ) (z : PrefixTrace (lowerCommonSteps n))
    (d q : ℕ→ℕ) (Select : ℕ→Graph→DegreeGateHostMarkedObject→Prop)
    (grad : ℕ→Graph→Edge→ℝ) : ℝ :=
  ∑ i∈range (lowerCommonSteps n), ∫ b in (0:ℝ)..1,
    let G := longInjectiveAcceptedHostAt (physicalCompleteGraph n) z i
    (1-b)*longInjectiveActualDeepScore n (d i) (q i) G (Select i G) (grad i G) b

/-- After fixing the finite residual-depth schedule q, choose one
actual deep cutoff per index, uniformly over original prefix graphs.
For eps=n^{-K-5} the complete original accepted integral is at most n^{-K}. -/
theorem longInjective_actual_accepted_deep_tail
    (n : ℕ) (hn : 12≤n) (base : Offer) (q : ℕ→ℕ) (K : ℝ) :
    ∃ D : ℕ→ℕ,∀ (z : PrefixTrace (lowerCommonSteps n))
      (grad : ℕ→Graph→Edge→ℝ),
      traceGood (fun i G=>G.Sublist (physicalCompleteGraph n) ∧
        (liveProposals (physicalCompleteOffers n) G).Nonempty ∧
        ∀ e∈G,|grad i G e|≤(n:ℝ)) 0 (physicalCompleteGraph n) z →
      ∀ (d : ℕ→ℕ), (∀ i,D i≤d i) →
      ∀ Select : ℕ→Graph→DegreeGateHostMarkedObject→Prop,
      |longInjectiveAcceptedDeepIntegral n z d q Select grad|≤(n:ℝ)^(-K) := by
  let x := (n:ℝ)
  let ε := x^(-(K+5))
  have hx : 0<x := by unfold x; exact_mod_cast (show 0<n by omega)
  have hε : 0<ε := Real.rpow_pos_of_pos hx _
  let B (i : ℕ) := longInjective_actual_deep_uniform_subgraphs n (q i) base ε hε
  let D (i : ℕ) := Classical.choose (B i)
  refine ⟨D,?_⟩
  intro z grad hGood d hd Select
  let P := x^3*ε
  let F (i : ℕ) (b : ℝ) :=
    let G := longInjectiveAcceptedHostAt (physicalCompleteGraph n) z i
    (1-b)*longInjectiveActualDeepScore n (d i) (q i) G (Select i G) (grad i G) b
  have hI (i : ℕ) : IntervalIntegrable (F i) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      (longInjective_actual_deep_continuous n (d i) (q i) _ _ _)).intervalIntegrable _ _
  have hPt (i : ℕ) (hi : i<lowerCommonSteps n) (b : ℝ) (hb : b∈Set.Icc 0 1) : |F i b|≤P := by
    let G := longInjectiveAcceptedHostAt (physicalCompleteGraph n) z i
    have H := longInjective_accepted_stage_good _ 0 _ z hGood i hi.le
    rw [zero_add] at H
    let a := ENNReal.ofReal b
    letI : Fact (a≤1) := ⟨by simpa [a] using ENNReal.ofReal_le_ofReal hb.2⟩
    have ha : a.toReal=b := ENNReal.toReal_ofReal hb.1
    have Hd := longInjective_actual_deep_score_cap n (d i) (q i) G
      (Select i G) (grad i G) b ε hε.le H.2.1 H.2.2 (by
      intro e he τ hτ
      have Ht := Classical.choose_spec (B i) G H.1 e he τ (mem_filter.mp hτ).1
        (d i) (hd i) a (Select i G)
      simpa only [ha] using Ht)
    change |(1-b)*longInjectiveActualDeepScore n (d i) (q i) G (Select i G) (grad i G) b|≤P
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.2)]
    exact (mul_le_mul_of_nonneg_left Hd (sub_nonneg.mpr hb.2)).trans
      (mul_le_of_le_one_left (by positivity : 0≤P) (by linarith only [hb.1]))
  change |∑ i∈range (lowerCommonSteps n),∫ b in (0:ℝ)..1,F i b|≤_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i∈range (lowerCommonSteps n),P := by
      refine sum_le_sum fun i hi => (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
      have H := intervalIntegral.integral_mono_on zero_le_one (hI i).abs
        (intervalIntegrable_const (c:=P)) (fun b hb=>hPt i (mem_range.mp hi) b hb)
      simpa using H
    _ = (lowerCommonSteps n:ℝ)*P := by simp
    _ ≤ x^2*P := mul_le_mul_of_nonneg_right
      (by unfold x; exact_mod_cast longInjective_actual_shared_steps_le_square n hn) (by positivity)
    _ = _ := by
      unfold P ε
      calc
        _ = x^(5:ℝ)*x^(-(K+5)) := by rw [show x^(5:ℝ) = x^(5:ℕ) by norm_cast]; ring
        _ = _ := by rw [←Real.rpow_add hx];congr 1;ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

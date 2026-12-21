module

public import TerminalDegreeLateEnergyPortableTransfer
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Finset Filter Topology CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation GlobalRankLaw Catalog FirstMoment IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

def lateDegreePortableGuard (η a : ℝ) (j n : ℕ) (i : ℕ) (G : Graph) : Prop :=
  portableLiveRowGuard η n ((n:ℝ)^(-a)) i G ∧
    (∀ v : Fin n,((lateDegreeHostRow n G v).card:ℝ)≤3*((n:ℝ)*sharedBFLp n i)) ∧
    wheelGuard n (actualCut η n) (2^(j+1)-3) (n.choose 2:ℝ) ((n:ℝ)^(-a/4)) i G

set_option maxHeartbeats 2500000 in
theorem native_actual_terminal_degree_energy_portable_finite {a η : ℝ}
    (ha : 0<a) (hη : 0<η) (hη1 : η≤1/2) (haη : a≤2*η)
    (j k : ℕ) (hj : 3≤2^(j+1)) (hSize : 1≤(2*η)*((2^j-1:ℕ):ℝ))
    (hk : 8≤((a/4)/(2*((2^(j+1):ℕ):ℝ)))*(k:ℝ)) (base : Offer) :
    ∀ᶠ n : ℕ in atTop,∀ t : ℝ,0<t →
    let H := actualCut η n
    let T := physicalCompleteOffers n
    let g := physicalCompleteGraph n
    let good := lateDegreePortableGuard η a j n
    let P := prefixLaw T H g
    prob (nativeRankSampleLaw n) (fun r=>decide (t<nativeActualTerminalEnergy n r))≤
      prob P (fun w=>decide (¬traceGood good 0 g w))+
      prob P (fun w=>decide (traceGood good 0 g w ∧ t/4<
        terminalVectorEnergy (lateDegreePredictor n (host g w) (lateDegreeRootPay n base (host g w)))))+
      4/t*(6*(n:ℝ)^(3/2+η)+3*((n:ℝ)^3*lateDegreePortableError η a 8 2 3 n)) := by
  let good (n : ℕ) := lateDegreePortableGuard η a j n
  have hGs (n i : ℕ) (G : Graph) (h : good n i G) :
      portableLiveRowGuard η n ((n:ℝ)^(-a)) i G := h.1
  filter_upwards [late_degree_portable_annealed_wedge_risk hη hη1 ha 8 (by norm_num) good hGs,
    late_degree_portable_wedge_compare ha hη hη1 haη j k hj hSize hk 8 (by norm_num),
    eventually_ge_atTop (12:ℕ)] with n hRisk hW hn
  intro t ht H T g good' P
  apply native_actual_terminal_degree_energy_portable_risk_family n H (by omega) base
    (6*(n:ℝ)^(3/2+η)) ((n:ℝ)^3*lateDegreePortableError η a 8 2 3 n)
    t (by positivity) ht good' (lateDegreePortableAllWedgeRisk η 8 n) _ hRisk
  intro G h
  have hLive := late_degree_arbitrary_cut_live hη.le hη1 hn G a ha h.1.2.1
    (by exact h.1.2.2)
  refine (late_degree_physical_suffix_energy n T G (lateDegreeRootPay n base G)
      (lateDegreePortableWedgeRisk η 8 n G) (late_degree_rootPay_range n base G)
      (hW G h.1.2.1 (by exact h.1.2.2) h.2.2 base hLive)).trans ?_
  refine add_le_add (late_degree_arbitrary_cut_diagonal hη.le hη1 hn G h.2.1)
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold lateDegreePortableAllWedgeRisk
  apply sum_le_sum
  intro v _
  refine (sum_le_sum (fun y _=>sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _=>
    late_degree_portable_wedge_risk_nonneg η 8 n G v y z))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _=>sum_nonneg (fun z _=>
    late_degree_portable_wedge_risk_nonneg η 8 n G v y z))

#print axioms native_actual_terminal_degree_energy_portable_finite
end
end JSP960.TerminalDegreeAdaptive

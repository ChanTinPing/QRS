module

public import TerminalEdgeMassNativeSuffixRankTransfer
public import BookPrivateCavitySameMStaticTrueDegreeGateHostEdgeMassHandshake
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CriticalQuery JSP960.CriticalQuery.Predictable JSP960.CriticalQuery.FixedSample
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival PrefixMixture PrefixCompletion GlobalRankLaw JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators
noncomputable section

theorem finite_wedge_amortized_first_bias {V : Type*} [DecidableEq V] (S : Finset V)
    (a : V→ℝ) (E : V→V→ℝ) (D : ℝ) (hD : 0<D)
    (hS : D≤(S.card:ℝ)-1) (hE : ∀ y z,0≤E y z)
    (hLocal : ∀ y∈S,∀ z∈S,y≠z→|a y|≤E y z) :
    |∑ y∈S,a y|≤(∑ y∈S,∑ z∈S,E y z)/D := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (le_div_iff₀ hD).mpr
  rw [sum_mul]
  apply sum_le_sum
  intro y hy
  have hCard : ((S.erase y).card:ℝ)=(S.card:ℝ)-1 := by
    rw [card_erase_of_mem hy,Nat.cast_sub (card_pos.mpr ⟨y,hy⟩),Nat.cast_one]
  have h := mul_le_mul_of_nonneg_left (hS.trans_eq hCard.symm) (abs_nonneg (a y))
  refine h.trans ?_
  rw [mul_comm,←nsmul_eq_mul,←sum_const]
  exact (sum_le_sum (fun z hz=>hLocal y hy z (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm)).trans
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun z _ _=>hE y z))

set_option maxHeartbeats 950000 in
theorem thin_suffix_edge_sum_mean_bias_amortized (n : ℕ) (G : Graph) (base : Offer)
    (D q : ℝ) (hD : 0<D)
    (hS : ∀ v : Fin n,D≤((lateDegreeHostRow n G v).card:ℝ)-1)
    (hLocal : ∀ v y z : Fin n,y∈lateDegreeHostRow n G v→z∈lateDegreeHostRow n G v→y≠z→
      |prob (suffixLaw (physicalCompleteOffers n) G)
        (fun w=>decide (canonicalEdge v.val y.val∈suffixTerminal (physicalCompleteOffers n) G w)) -
        lateDegreeRootPay n base G v y|≤lateDegreeWedgeRisk q n G v y z) :
    let T := physicalCompleteOffers n
    |PrefixMixture.mean (suffixLaw T G) (fun w=>(∑ v,lateDegreeActual n (suffixTerminal T G w) v)/2)-
      (∑ v,lateDegreePredictor n G (lateDegreeRootPay n base G) v)/2|≤
      lateDegreeAllWedgeRisk q n G/(2*D) := by
  intro T
  let A (v : Fin n) := lateDegreeHostRow n G v
  let M (v y : Fin n) := prob (suffixLaw T G) (fun w=>decide (canonicalEdge v.val y.val∈suffixTerminal T G w))
  let P := lateDegreeRootPay n base G
  let R := lateDegreeWedgeRisk q n G
  have hActual (w : SuffixRanks T G) (v : Fin n) :
      lateDegreeActual n (suffixTerminal T G w) v =
        ∑ y∈A v,bit (decide (canonicalEdge v.val y.val∈suffixTerminal T G w)) := by
    rw [late_degree_actual_bits]
    apply sum_congr rfl
    intro y hy
    have hne := ((degree_physical_site_iff G v y).mp hy).1
    unfold degreePhysicalGraph
    simp [hne,BookJointSurvival.edge,canonicalEdge]
    rfl
  have hMean : PrefixMixture.mean (suffixLaw T G) (fun w=>(∑ v,lateDegreeActual n (suffixTerminal T G w) v)/2)=
      ((∑ v,∑ y∈A v,M v y)/2) := by
    unfold PrefixMixture.mean
    simp_rw [hActual,←mul_div_assoc,mul_sum]
    rw [←sum_div,sum_comm]
    congr 1
    apply sum_congr rfl
    intro v _
    rw [sum_comm]
    rfl
  rw [hMean,←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold lateDegreePredictor
  change |(∑ v,∑ y∈A v,M v y)-(∑ v,∑ y∈A v,P v y)|/2≤_
  rw [←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  have hRaw : |∑ v,∑ y∈A v,(M v y-P v y)|≤lateDegreeAllWedgeRisk q n G / D := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold lateDegreeAllWedgeRisk
    rw [Finset.sum_div]
    apply sum_le_sum
    intro v _
    refine (finite_wedge_amortized_first_bias (A v) (fun y=>M v y-P v y) (R v) D hD
      (hS v) (late_degree_actual_wedge_risk_nonneg q n G v) (fun y hy z hz hn=>hLocal v y z hy hz hn)).trans ?_
    apply div_le_div_of_nonneg_right _ hD.le
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ (A v)) (fun y _ _=>sum_nonneg fun z _=>
      late_degree_actual_wedge_risk_nonneg q n G v y z)).trans
    exact sum_le_sum fun y _=>sum_le_sum_of_subset_of_nonneg (subset_univ (A v))
      (fun z _ _=>late_degree_actual_wedge_risk_nonneg q n G v y z)
  exact (div_le_div_of_nonneg_right hRaw (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

#print axioms thin_suffix_edge_sum_mean_bias_amortized

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

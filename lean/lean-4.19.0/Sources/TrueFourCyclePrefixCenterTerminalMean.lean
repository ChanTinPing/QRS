module

public import TrueFourCyclePrefixCenterJensen
public import CriticalQueryActualLateNativeHostGate
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter JSP960.CriticalQuery.FixedSample JSP960.TerminalDegreeAdaptive
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

theorem native_terminal_edgemass_mean_abs_degree_bound (k : ℝ) (hk : 0≤k) :
    ∀ᶠ n : ℕ in atTop,
      mean (actualRankLaw (physicalCompleteOffers n)) (fun r =>
        |nativeActualTerminalEdges n r-(n:ℝ)*nativeDegreeScale n/2|) ≤
          terminalHostDegreeRadius n*((n:ℝ)*nativeDegreeScale n/2)+
            2*(n:ℝ)^2*(n:ℝ)^(-k) := by
  filter_upwards [terminal_host_degree_bad_small k hk,eventually_ge_atTop (1:ℕ)] with n hBad hn
  let P := actualRankLaw (physicalCompleteOffers n)
  let κ := terminalHostDegreeRadius n
  let N := (n:ℝ)
  let d := nativeDegreeScale n
  let c := N*d/2
  have hn1 : 1≤N := by dsimp [N]; exact_mod_cast hn
  have hn0 : 0≤N := by positivity
  have hd : 0≤d := by unfold d nativeDegreeScale; positivity
  have hdU : d≤N := by
    unfold d nativeDegreeScale
    apply (Real.sqrt_le_iff).mpr ⟨hn0,?_⟩
    nlinarith only [hn1,sq_nonneg (N-1)]
  have hκ : 0≤κ := by unfold κ terminalHostDegreeRadius; positivity
  have hC : 0≤κ*c := by unfold c; positivity
  have hGood (r : OriginalRank n) : terminalHostDegreeBad n r=false →
      |nativeActualTerminalEdges n r-c|≤κ*c := by
    intro hG
    let G := terminalSampleHost n r
    have hD (v : Fin n) : |((G.degree v):ℝ)-d|≤κ*d := by
      apply le_of_not_gt
      intro h
      have hDeg : (G.degree v:ℝ)=degreeReal G v := by
        unfold degreeReal
        rw [←SimpleGraph.card_neighborFinset_eq_degree]
        have E : G.neighborFinset v = neighbors G v := by
          ext u
          simp [neighbors,hostHits]
        rw [E]
      rw [hDeg] at h
      have H : terminalHostDegreeBad n r=true := (t4ClassicalBit_iff _).mpr ⟨v,h⟩
      simp [hG] at H
    have hSum : (∑ v : Fin n,(G.degree v:ℝ))=2*(G.edgeFinset.card:ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hAux : (∑ v : Fin n, ((G.degree v:ℝ)-d))=2*(nativeActualTerminalEdges n r-c) := by
      change _=2*((G.edgeFinset.card:ℝ)-c)
      rw [sum_sub_distrib,hSum]
      simp [c,N]
      ring
    have hB := (abs_sum_le_sum_abs (fun v : Fin n=>(G.degree v:ℝ)-d) univ).trans
      (sum_le_sum (fun v _=>hD v))
    rw [hAux,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at hB
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hB
    dsimp [c,N]
    nlinarith only [hB]
  have hBound (r : OriginalRank n) : |nativeActualTerminalEdges n r-c|≤N^2 := by
    let G := terminalSampleHost n r
    have hSum : (∑ v : Fin n,(G.degree v:ℝ))=2*(G.edgeFinset.card:ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hD (v : Fin n) : (G.degree v:ℝ)≤N := by
      have H := card_le_univ (G.neighborFinset v)
      change (G.neighborFinset v).card≤_ at H
      rw [Fintype.card_fin] at H
      rw [←SimpleGraph.card_neighborFinset_eq_degree]
      dsimp [N]
      exact_mod_cast H
    have hB := sum_le_sum (s:=univ) (fun v _=>hD v)
    rw [hSum] at hB
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hB
    change |(G.edgeFinset.card:ℝ)-c|≤N^2
    apply abs_le.mpr
    have hc0 : 0≤c := by unfold c; positivity
    have hcU : c≤N^2/2 := by unfold c; nlinarith only [mul_le_mul_of_nonneg_left hdU hn0]
    exact ⟨by nlinarith [Nat.cast_nonneg (α:=ℝ) G.edgeFinset.card],by nlinarith⟩
  calc
    _ ≤ mean P (fun r=>κ*c+N^2*bit (terminalHostDegreeBad n r)) := by
      unfold mean
      apply sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_left _ (P.weight_nonneg r hr)
      cases E : terminalHostDegreeBad n r
      · simpa [E,bit] using hGood r E
      · simpa [E,bit] using (hBound r).trans (le_add_of_nonneg_left hC)
    _ = κ*c+N^2*prob P (terminalHostDegreeBad n) := by
      unfold mean prob
      simp_rw [mul_add,sum_add_distrib,←sum_mul]
      rw [P.total,one_mul]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    _ ≤ _ := by
      have hT := mul_le_mul_of_nonneg_left hBad (sq_nonneg N)
      dsimp [P,c,κ,N,d] at *
      nlinarith only [hT]

#print axioms native_terminal_edgemass_mean_abs_degree_bound
end
end JSP960.TrueFourCycle

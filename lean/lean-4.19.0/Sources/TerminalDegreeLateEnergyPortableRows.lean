module

public import TerminalDegreeLateEnergyPortableCut
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Finset
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookSingleSurvival IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

/-- No canonical stop or parity law enters the conversion of a relative
live-row estimate into nonempty physical suffix offers. -/
theorem late_degree_arbitrary_cut_live {η : ℝ} (hη₀ : 0≤η) (hη₁ : η≤1/2)
    {n : ℕ} (hn : 12≤n) (G : Graph) (a : ℝ) (ha : 0<a)
    (hG : CompleteAcceptedAt n (actualCut η n) G)
    (hRows : ∀ e∈G.toFinset,
      |((edgeHitChoices (liveProposals (physicalCompleteOffers n) G) e).card:ℝ)-
          actualCodegreeTarget η n|≤(n:ℝ)^(-a)*actualCodegreeTarget η n) :
    (liveProposals (physicalCompleteOffers n) G).Nonempty := by
  obtain ⟨_,hM,_⟩ := complete_accepted_geometry hG
  have hReal : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hCorr := integer_cut_polynomial_corridor hη₀ hη₁ hn
  have hp : 0<actualFraction η n := (Real.rpow_pos_of_pos hReal _).trans_le hCorr.1
  have hD : 0<actualCodegreeTarget η n := (Real.rpow_pos_of_pos hReal _).trans_le hCorr.2.2.1
  have hBase : 0<lowerCommonM₀ n := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  have hm : lowerCommonM₀ n-3*(actualCut η n:ℝ)=lowerCommonM₀ n*actualFraction η n := by
    change _ = lowerCommonM₀ n*((lowerCommonM₀ n-3*(actualCut η n:ℝ))/lowerCommonM₀ n)
    field_simp [hBase.ne']
  have hCardReal : 0<(G.toFinset.card:ℝ) := by rw [hM,hm]; positivity
  have hCard : 0<G.toFinset.card := by exact_mod_cast hCardReal
  obtain ⟨e,he⟩ := card_pos.mp hCard
  have hRow := hRows e he
  have hLt : (n:ℝ)^(-a)<1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (show 1<n by omega)) (by linarith)
  by_contra hEmpty
  have h0 : liveProposals (physicalCompleteOffers n) G=∅ := not_nonempty_iff_eq_empty.mp hEmpty
  rw [h0] at hRow
  simp only [edgeHitChoices,filter_empty,card_empty,Nat.cast_zero,zero_sub,abs_neg,abs_of_pos hD] at hRow
  exact (not_le_of_gt (by simpa using mul_lt_mul_of_pos_right hLt hD)) hRow

/-- Arbitrary-cut diagonal bound; only a pointwise physical degree cap, not
the hard-wired T4 good event, is requested. -/
theorem late_degree_arbitrary_cut_diagonal {η : ℝ} (hη₀ : 0≤η) (hη₁ : η≤1/2)
    {n : ℕ} (hn : 12≤n) (G : Graph)
    (hCap : ∀ v : Fin n,((lateDegreeHostRow n G v).card:ℝ)≤3*((n:ℝ)*actualFraction η n)) :
    (∑ v : Fin n,((lateDegreeHostRow n G v).card:ℝ))≤6*(n:ℝ)^(3/2+η) := by
  have hx : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hCorr := integer_cut_polynomial_corridor hη₀ hη₁ hn
  have hHi : actualFraction η n≤2*(n:ℝ)^(η-1/2) := by
    rw [Real.rpow_sub hx,←mul_div_assoc]
    exact hCorr.2.1
  calc
    _ ≤ ∑ _v : Fin n,3*((n:ℝ)*actualFraction η n) := sum_le_sum (fun v _=>hCap v)
    _ = (n:ℝ)*(3*((n:ℝ)*actualFraction η n)) := by simp
    _ ≤ (n:ℝ)*(3*((n:ℝ)*(2*(n:ℝ)^(η-1/2)))) := by gcongr
    _ = _ := by
      have hP : (n:ℝ)*(n:ℝ)*(n:ℝ)^(η-1/2)=(n:ℝ)^(3/2+η) := by
        rw [←pow_two,←Real.rpow_natCast,←Real.rpow_add hx]
        congr 1
        push_cast
        ring
      linarith only [hP]

#print axioms late_degree_arbitrary_cut_live
#print axioms late_degree_arbitrary_cut_diagonal
end
end JSP960.TerminalDegreeAdaptive

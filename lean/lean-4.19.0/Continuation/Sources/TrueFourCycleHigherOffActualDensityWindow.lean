module

public import TrueFourCycleHigherOffDensityRankTower
public import TerminalEdgeMassNativeSuffixMeanBiasActual
public import BookPrivateCavitySameMStaticTrueDegreeNativeBands
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalDegreeAdaptive JSP960.CriticalQuery.FixedSample
open Filter Finset
open scoped BigOperators Topology Classical
noncomputable section

def higherOffWindowLow (n : ℕ) : ℝ := (7/20:ℝ)*(n:ℝ)*Real.sqrt n
def higherOffWindowHigh (n : ℕ) : ℝ := (143/400:ℝ)*(n:ℝ)*Real.sqrt n

def higherOffTerminalScoreBad (n : ℕ) (G : Graph) : Bool :=
  decide (nativeTerminalEdgeMassScore n G < higherOffWindowLow n ∨
    higherOffWindowHigh n < nativeTerminalEdgeMassScore n G)

theorem higher_off_terminal_score_bad_implies_degree_bad (n : ℕ) (r : OriginalRank n) :
    let G := actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r
    higherOffTerminalScoreBad n G=true →
      nativeTerminalDegreeBad n ((0.70:ℝ)*Real.sqrt n) ((0.715:ℝ)*Real.sqrt n) G=true := by
  intro G hBad
  by_cases h : nativeTerminalDegreeBad n ((0.70:ℝ)*Real.sqrt n) ((0.715:ℝ)*Real.sqrt n) G=true
  · exact h
  · exfalso
    have hWin (i : Fin n) : (0.70:ℝ)*Real.sqrt n≤(degree G i.val:ℝ) ∧
        (degree G i.val:ℝ)≤(0.715:ℝ)*Real.sqrt n := by
      constructor
      · apply Classical.byContradiction
        intro hn
        exact h ((t4ClassicalBit_iff _).mpr ⟨i,Or.inl (lt_of_not_ge hn).le⟩)
      · apply Classical.byContradiction
        intro hn
        exact h ((t4ClassicalBit_iff _).mpr ⟨i,Or.inr (lt_of_not_ge hn).le⟩)
    have hs : (∑ i : Fin n,(degree G i.val:ℝ))=2*(G.length:ℝ) := by
      exact_mod_cast physicalRank_degree_sum n G (fun _=>physicalRankTerminal_labels n r)
    have hlo : (n:ℝ)*((0.70:ℝ)*Real.sqrt n) ≤ (∑ i : Fin n,(degree G i.val:ℝ)) := by
      have H := Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin n))) (fun i _ => (hWin i).1)
      simpa [Finset.sum_const,nsmul_eq_mul,mul_comm,mul_left_comm] using H
    have hhi : (∑ i : Fin n,(degree G i.val:ℝ))≤(n:ℝ)*((0.715:ℝ)*Real.sqrt n) := by
      have H := Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin n))) (fun i _ => (hWin i).2)
      simpa [Finset.sum_const,nsmul_eq_mul,mul_comm,mul_left_comm] using H
    have hLen : nativeTerminalEdgeMassScore n G=(G.length:ℝ) := by
      change nativeTerminalEdgeMassScore n (actualRankTerminal (physicalCompleteOffers n)
        (physicalCompleteGraph n) r) = ((actualRankTerminal (physicalCompleteOffers n)
        (physicalCompleteGraph n) r).length:ℝ)
      rw [native_terminal_edge_score_eq_original_count n r,native_terminal_edges_eq_literal_length]
      rfl
    have hB := of_decide_eq_true hBad
    rw [hLen] at hB
    rw [hs] at hlo hhi
    unfold higherOffWindowLow higherOffWindowHigh at hB
    rcases hB with hB|hB <;> nlinarith only [hB,hlo,hhi]

theorem eventually_higher_off_actual_terminal_score_bad (k : ℝ) (hk : 0≤k) :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>
        higherOffTerminalScoreBad n (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r))
        ≤2*(n:ℝ)^(-k) := by
  filter_upwards [degree_energy_native_window_tail k hk] with n h
  apply le_trans _ h
  apply prob_mono_on
  intro r _ hr
  exact higher_off_terminal_score_bad_implies_degree_bad n r hr

theorem eventually_higher_off_conditional_score_bad_prefix (k : ℝ) (hk : 0≤k) :
    ∀ᶠ n : ℕ in atTop,
      prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun h=>decide ((n:ℝ)⁻¹<higherOffConditionalTerminalBad (physicalCompleteOffers n)
          (host (physicalCompleteGraph n) h) (higherOffTerminalScoreBad n)))≤
        2*(n:ℝ)^(-(k-1)) := by
  filter_upwards [eventually_higher_off_actual_terminal_score_bad k hk,
    eventually_gt_atTop (0:ℕ)] with n h hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ht := higher_off_conditional_bad_markov (physicalCompleteOffers n) (lowerCommonSteps n)
    (physicalCompleteGraph n) (completeInitial_nodup n) (higherOffTerminalScoreBad n) (n:ℝ)⁻¹
    (inv_pos.mpr hn')
  apply ht.trans ((div_le_div_of_nonneg_right h (inv_nonneg.mpr hn'.le)).trans_eq ?_)
  rw [div_inv_eq_mul, mul_assoc]
  congr 1
  calc
    (n:ℝ)^(-k)*(n:ℝ) = (n:ℝ)^(-k)*(n:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
    _ = (n:ℝ)^(-(k-1)) := by
      rw [←Real.rpow_add hn']
      congr 1
      ring

#print axioms eventually_higher_off_conditional_score_bad_prefix
end
end JSP960.TrueFourCycle

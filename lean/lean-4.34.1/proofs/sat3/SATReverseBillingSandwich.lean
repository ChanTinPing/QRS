module

public import SATReverseFullDecision
public import SATReverseReadPrice
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ} {Γ : SignedReports d}

theorem decision_sandwich (h : CountableBayes d Γ) (K : Arms d) (n j : ℕ) {δ : ℝ}
    (hδ : ∀ s,reportError h.fixed K.read s ≤ δ) :
    |bill d n j K.familyC - bill d n j K.familyV| ≤ 2*cost d n + 3*scale n * δ := by
  obtain ⟨E,hE⟩ := CountableBayes.has_full h
  have h1 := mul_le_mul_of_nonneg_left (hδ true) (scale_pos n).le
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (hδ false) (hδ false)) (scale_pos n).le
  rw [abs_le]
  constructor
  · rw [neg_le,neg_sub]
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨a,ha,hr⟩ := near_policy K.familyV n he
    have hlow (i : Fin 3) :
        bill d n j K.familyV - cost d n - ε - 2*scale n*δ ≤
        inPay h.fixed n j i (adapt E (champion d j) i) := by
      apply le_trans _ (champion_beats h n j E (hE true) i (obey_meas ha i))
      linarith only [(abs_le.mp (in_gap h K n j i ha)).1,h2,witness_lower K.familyV n j he hr i]
    have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hlow i)
    rw [←adapter_sum h.fixed n j E (champion_meas d j),Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
    linarith only [hs,h1,(abs_le.mp (out_gap h.fixed K n j 0 (champion_meas d j))).2,
      witness_upper K.familyC n j (a:=fun z=>champion d j z.1) (fun _=>champion_meas d j _) 0]
  · apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨a,ha,hr⟩ := near_right K n he
    have hhigh (i : Fin 3) : inPay h.fixed n j i (adapt E a i) ≤
        bill d n j K.familyV + cost d n + 2*scale n*δ := by
      have hq := quoteRule_meas i (adapt_meas E ha i)
      have hv := (abs_le.mp (in_gap h K n j i hq)).2
      rw [obey_quote] at hv
      linarith only [hv,h2,witness_upper K.familyV n j hq i]
    have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hhigh i)
    rw [←adapter_sum h.fixed n j E ha,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
    linarith only [hs,h1,(abs_le.mp (out_gap h.fixed K n j 0 ha)).1,
      witness_lower K.familyC n j he hr 0]

#print axioms decision_sandwich
end Response.SATModel.ReverseReport.Cavity

module

public import BookPrivateCavitySameMStaticTrueDegreeAuxPhysicalL2Rate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter Real
open scoped BigOperators Classical Topology
noncomputable section

theorem degree_gate_host_template_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2)
    (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ lowerCommonSteps N, ∀ v : ℕ,∀ E : Finset Edge,
      (∀ e∈E,e.1<e.2 ∧ e.2<v+1) →
      (E.card : ℝ)≤K*(Real.log (N:ℝ))^2 →
      let A : Finset (Fin (v+1)→Fin N) := Finset.univ.filter Function.Injective
      let p := degreeAuxMass N h/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (degreeAuxTemplateCount A (degreeAuxPhysicalMotif E)) h 0 (physicalCompleteGraph N)
          ≤ (1+2*(N:ℝ)^(-c))*(N:ℝ)^(v+1)*p^(E.card:ℝ) := by
  filter_upwards [degree_aux_logsize_relative hc hca hcw hcm K,eventually_ge_atTop (12:ℕ)] with N hR hN
  intro h hh v E hOrd hSize A p
  obtain ⟨hp,_,_⟩ := aux_cut_log N h hN hh
  let T := physicalCompleteOffers N
  let good := t4ActualGood N a
  let F := degreeAuxPhysicalMotif (N:=N) (v:=v) E
  let z : DegreeAuxState := ⟨physicalCompleteGraph N,false⟩
  have hD := degree_aux_dominates_actual_good T good (degreeAuxTemplateCount A F)
    (fun G => by
      unfold degreeAuxTemplateCount
      exact Finset.sum_nonneg fun _ _ => by unfold degreeAuxSeedPay; split_ifs <;> norm_num)
    h 0 (physicalCompleteGraph N)
  change _ ≤ degreeAuxMean T good (degreeAuxTemplateCount A F) h 0 z at hD
  refine hD.trans ?_
  rw [degree_aux_mean_template_first]
  have hLocal (f : Fin (v+1)→Fin N) (hf : f∈A) :
      degreeAuxMean T good (degreeAuxSeedPay (F f)) h 0 z
        ≤ (1+2*(N:ℝ)^(-c))*p^(E.card:ℝ) := by
    obtain ⟨hSub,hCard⟩ := degree_aux_physical_motif_complete E hOrd f (mem_filter.mp hf).2
    have hl := hR h hh (F f) hSub (by rw [hCard]; exact hSize)
    dsimp only at hl
    rw [hCard] at hl
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mp hl.2
  have hCard : (A.card : ℝ) ≤ (N:ℝ)^(v+1) := by
    have hn := card_filter_le (s:=(univ : Finset (Fin (v+1)→Fin N))) Function.Injective
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin] at hn
    exact_mod_cast hn
  calc
    _ ≤ ∑ _f∈A, (1+2*(N:ℝ)^(-c))*p^(E.card:ℝ) := sum_le_sum hLocal
    _ = (A.card:ℝ) * ((1+2*(N:ℝ)^(-c))*p^(E.card:ℝ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      calc
        _ ≤ (N:ℝ)^(v+1) * ((1+2*(N:ℝ)^(-c))*p^(E.card:ℝ)) :=
          mul_le_mul_of_nonneg_right hCard (by positivity)
        _ = _ := by ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

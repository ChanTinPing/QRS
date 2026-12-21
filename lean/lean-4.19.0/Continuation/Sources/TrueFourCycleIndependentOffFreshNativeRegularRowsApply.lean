module

public import TrueFourCycleIndependentOffFreshNativeNamedApply
public import TrueFourCycleIndependentOffFreshNativeRegularRelativeBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set Filter JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Uniform two-sided physical calibration plugs into the exact
ordinary off-roster fibers. The cutoff is applied before choosing
any of the two marked addresses or any positive clock values. -/
theorem off_fresh_actual_regular_rows_apply
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (a : ℝ≥0∞) [Fact (a≤1)] (N d : ℕ) (e : Edge) (he : e∈g) (p : Option Offer)
    (m n : DegreeGateWordOffer) (hm : m∈degreeGateDirectRoster T d e p)
    (hn : n∈degreeGateDirectRoster T d e p)
    (hDM : N+m.1.length+1≤d) (hDN : N+n.1.length+1≤d)
    (C : DegreeGateWordOffer→ℝ) (s h δ : ℝ) (hs : s∈Set.Icc 0 1)
    (hM : DegreeGatePositiveSpine C s m.1) (hN : DegreeGatePositiveSpine C s n.1)
    (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2)
    (hRow : ∀ j≥N,∀ (r : CutEdge g) (Z : Finset Offer),Z.card≤3→∀ t∈Set.Icc (0:ℝ) 1,
      let K := degreeGateEdgeCatalog T
      |(∏ q∈(K.offers r.1)\Z,
        (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j r.1 q t).toReal))-
        degreeGateModelQ h t|≤δ*degreeGateModelQ h t) :
    let G := degreeGateDirectRoster T d e p
    let V := degreeGateVisitWords G e m n
    let P := degreeGatePositiveSelected G m n
    let O := degreeGateMixedOff G e m n
    let K := degreeGateEdgeCatalog T
    let F W t := 1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a)
      (d-W.length-1) (degreeGateWordEnd e W) t (degreeGateIncoming C s W)).toReal
    let M := degreeGateModelQ h s * ∏ q∈P,(degreeGateModelQ h (C q))^2
    |(∏ o∈O,F o.1 o.2)-M|≤(Real.exp (2*(V.card:ℝ)*δ)-1)*M := by
  intro G V P O K F M
  have h0 := off_fresh_regular_rows_relative T d e p m n hm hn C s
    (degreeGateModelQ h) F (fun _=>δ) (fun _ _=>Real.exp_pos _) (fun _ _=>⟨hδ₀,hδ₁⟩)
  have h1 : ∀ W∈V,
      |(∏ q∈degreeGateFirstOffers T (degreeGateWordEnd e W) (degreeGateWordLast p W)\
        degreeGateVisitSelected T e p m n W,F W q)-
        degreeGateModelQ h (degreeGateIncoming C s W)|≤
        δ*degreeGateModelQ h (degreeGateIncoming C s W) := by
    intro W hW
    have hV := (degree_gate_visit_words_exact T d e p m n hm hn W).mp hW
    have hM' := (degree_gate_direct_roster_spec T d e p m.1 m.2).mp hm
    have hN' := (degree_gate_direct_roster_spec T d e p n.1 n.2).mp hn
    have hInfo : degreeGateAllowedWord T e p W ∧ N≤d-W.length-1 ∧
        degreeGateIncoming C s W∈Set.Icc 0 1 := by
      rcases hV with hmV|hnV
      · obtain ⟨ha,hl⟩ := degree_gate_visits_legal T e p m.1 W hM'.1 hmV
        exact ⟨ha,by omega,degree_gate_visit_clock_window e m.1 W C s hs hM hmV⟩
      · obtain ⟨ha,hl⟩ := degree_gate_visits_legal T e p n.1 W hN'.1 hnV
        exact ⟨ha,by omega,degree_gate_visit_clock_window e n.1 W C s hs hN hnV⟩
    let r : CutEdge g := ⟨degreeGateWordEnd e W,List.mem_toFinset.mpr
      (degree_gate_allowed_word_end_live T g hT e p W he hInfo.1)⟩
    let Z := degreeGateVisitSelected T e p m n W ∪ (degreeGateWordLast p W).toList.toFinset
    obtain ⟨hZ,hZE⟩ := degree_gate_off_path_physical_omit T e p m n W
    rw [hZE]
    exact hRow _ hInfo.2.1 r Z hZ _ hInfo.2.2
  have hB := h0 h1
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_assoc] using hB

#print axioms off_fresh_actual_regular_rows_apply
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateRawPhysicalTail
public import BookPrivateCavitySameMStaticTrueDegreeGateRawTailUniform
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators ENNReal
noncomputable section

/-- The deeply truncated part remains negligible after selecting an
arbitrary original two-mark subroster. This must be proved *before*
taking the absolute value of the whole unfiltered original curvature. -/
theorem longInjective_raw_selected_deep_curvature
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q)
    (e : Edge) (he : e∈g) (p : Option Offer) (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)]
    (d L : ℕ) (s : ℝ) (hs : s∈Set.Icc 0 1) :
    let U := degreeGateDirectRoster T d e p
    let A := Finset.univ.filter fun q : ↥U => q.1.2=τ
    ∀ Keep : (↥U)→(↥U)→Bool,
    |2 * ((degreeGateTwoMarks A.toList).map fun z =>
      if (decide (L≤max z.1.1.1.length z.2.1.1.1.length)) && Keep z.1 z.2.1 then
        degreeGateMean (degreeGateDelta z.1 (degreeGateDelta z.2.1
          (degreeGateDirectPay T d e p s))) z.2.2 ∅ a.toReal else 0).sum| ≤
          2 * ((A.card : ℝ)^2 * (2 * (2^(2*d:ℕ)/(L.factorial:ℝ)))) := by
  intro U A Keep
  rw [←Finset.length_toList A]
  exact degree_gate_deep_curvature_abs A.toList
    (fun m n => (decide (L≤max m.1.1.length n.1.1.length)) && Keep m n)
    (fun m n R=>degreeGateMean (degreeGateDelta m (degreeGateDelta n
      (degreeGateDirectPay T d e p s))) R ∅ a.toReal)
    (2 * (2^(2*d:ℕ)/(L.factorial:ℝ))) (by positivity) (by
      intro m n R hM hB
      have hPerm := degree_gate_mark_remainder_perm A.toList (Finset.nodup_toList _) m n R hM
      rw [Finset.toList_toFinset] at hPerm
      dsimp only
      rw [degree_gate_mean_perm _ hPerm]
      have hDeep := of_decide_eq_true (Bool.and_eq_true_iff.mp hB).1
      exact degree_gate_raw_deep_coefficient g T hT e he p τ a d L m n s hs hDeep)

/-- Fixed actual host and typed seed; no uniform-in-d bound on the
chosen selection is required. A finite supremum may be taken over all
actual hosts, roots and types *after* fixing n and the residual q. -/
theorem longInjective_raw_selected_deep_uniform
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q)
    (u v : ℕ) (he : canonicalEdge u v∈g) (base τ : Offer) (q : ℕ) :
    ∃ E : ℕ→ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ (d : ℕ) (a : ℝ≥0∞) [Fact (a≤1)] (s : ℝ), s∈Set.Icc 0 1 →
        let U := degreeGateDirectRoster T d (canonicalEdge u v) none
        let A := Finset.univ.filter fun z : ↥U => z.1.2=τ
        ∀ Keep : (↥U)→(↥U)→Bool,
        |2 * ((degreeGateTwoMarks A.toList).map fun z =>
          if (decide (d-q≤max z.1.1.1.length z.2.1.1.1.length)) && Keep z.1 z.2.1 then
            degreeGateMean (degreeGateDelta z.1 (degreeGateDelta z.2.1
              (degreeGateDirectPay T d (canonicalEdge u v) none s))) z.2.2 ∅ a.toReal else 0).sum| ≤ E d := by
  let B := 1+2*(T.card:ℝ)
  let E (d : ℕ) := 4*((4*B^2)^d/((d-q).factorial:ℝ))
  refine ⟨E,?_,?_⟩
  · simpa [E] using (degree_gate_raw_factorial_tail (4*B^2) q).const_mul 4
  · intro d a ha s hs U A Keep
    have hA : (A.card:ℝ)≤B^d := by
      have H := card_filter_le (s:=(Finset.univ : Finset ↥U)) (fun z : ↥U => z.1.2=τ)
      simp only [Finset.card_univ,Fintype.card_coe] at H
      dsimp [B]
      exact_mod_cast H.trans (degree_gate_direct_card_growth T d u v base)
    refine (longInjective_raw_selected_deep_curvature g T hT (canonicalEdge u v) he none
      τ a d (d-q) s hs Keep).trans ?_
    calc
      _ ≤ 2*((B^d)^2*(2*(2^(2*d:ℕ)/((d-q).factorial:ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hA 2) (by positivity)) (by norm_num)
      _ = E d := by
        unfold E
        have h₂ : (2:ℝ)^(2*d) = 4^d := by rw [pow_mul]; norm_num
        have hB : (B^d)^2=(B^2)^d := by rw [←pow_mul,←pow_mul,Nat.mul_comm d 2]
        rw [mul_pow,h₂,hB]
        ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

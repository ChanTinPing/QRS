module

public import BookPrivateCavitySameMStaticTrueDegreeGateRawPhysicalTail
public import BookPrivateCavitySameMStaticTrueDegreeGateSyncRates
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal Topology
noncomputable section

theorem degree_gate_direct_card_growth (T : Finset Offer) (d u v : ℕ) (s₀ : Offer) :
    (degreeGateDirectRoster T d (canonicalEdge u v) none).card ≤ (1+2*T.card)^d := by
  have hE := Fintype.card_congr (degreeGateNativeAtlas u v s₀ T d)
  simp only [Fintype.card_coe] at hE
  rw [←hE]
  have h := degree_gate_layers_roster_growth T (degreeGateCoverStart u v s₀)
    (by simp [degreeGateCoverStart]) d
  exact h.1.trans (by simpa [degreeGateCoverStart] using h.2)

theorem degree_gate_raw_deep_curvature_uniform
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q)
    (u v : ℕ) (he : canonicalEdge u v∈g) (s₀ τ : Offer) (c : ℕ) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ (d : ℕ) (a : ℝ≥0∞) [Fact (a≤1)] (s : ℝ), s∈Set.Icc 0 1 →
        let U := degreeGateDirectRoster T d (canonicalEdge u v) none
        let A := Finset.univ.filter fun q : ↥U => q.1.2=τ
        |2 * ((degreeGateTwoMarks A.toList).map fun z =>
          if d-c ≤ max z.1.1.1.length z.2.1.1.1.length then
            degreeGateMean (degreeGateDelta z.1 (degreeGateDelta z.2.1
              (degreeGateDirectPay T d (canonicalEdge u v) none s))) z.2.2 ∅ a.toReal else 0).sum| ≤ E d := by
  let B := 1 + 2*(T.card : ℝ)
  let E (d : ℕ) := 4 * ((4*B^2)^d / ((d-c).factorial : ℝ))
  refine ⟨E, ?_, ?_⟩
  · simpa [E] using (degree_gate_raw_factorial_tail (4*B^2) c).const_mul 4
  · intro d a ha s hs U A
    have hA : (A.card : ℝ) ≤ B^d := by
      have h := card_filter_le (s := (Finset.univ : Finset ↥U)) (fun q : ↥U => q.1.2=τ)
      simp only [Finset.card_univ, Fintype.card_coe] at h
      have hN := h.trans (degree_gate_direct_card_growth T d u v s₀)
      dsimp [B]
      exact_mod_cast hN
    have h := degree_gate_raw_deep_curvature g T hT (canonicalEdge u v) he none τ a d (d-c) s hs
    refine h.trans ?_
    calc
      2 * ((A.card : ℝ)^2 * (2 * (2^(2*d:ℕ)/((d-c).factorial:ℝ)))) ≤
          2 * ((B^d)^2 * (2 * (2^(2*d:ℕ)/((d-c).factorial:ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hA 2) (by positivity)) (by norm_num)
      _ = E d := by
        unfold E
        have h₂ : (2 : ℝ)^(2*d) = 4^d := by rw [pow_mul]; norm_num
        have hB : (B^d)^2 = (B^2)^d := by rw [←pow_mul,←pow_mul,Nat.mul_comm d 2]
        rw [mul_pow,h₂,hB]
        ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

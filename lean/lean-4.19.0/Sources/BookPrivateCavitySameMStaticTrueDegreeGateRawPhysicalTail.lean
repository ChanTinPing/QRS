module

public import BookPrivateCavitySameMStaticTrueDegreeGateRawTail
public import Mathlib.Analysis.Normed.Algebra.Exponential
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal Topology
noncomputable section

theorem degree_gate_raw_deep_curvature
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q)
    (e : Edge) (he : e∈g) (p : Option Offer) (τ : Offer) (a : ℝ≥0∞) [Fact (a≤1)]
    (d L : ℕ) (s : ℝ) (hs : s∈Set.Icc 0 1) :
    let U := degreeGateDirectRoster T d e p
    let A := Finset.univ.filter fun q : ↥U => q.1.2=τ
    |2 * ((degreeGateTwoMarks A.toList).map fun z =>
      if L ≤ max z.1.1.1.length z.2.1.1.1.length then
        degreeGateMean (degreeGateDelta z.1 (degreeGateDelta z.2.1
          (degreeGateDirectPay T d e p s))) z.2.2 ∅ a.toReal else 0).sum| ≤
          2 * ((A.card : ℝ)^2 * (2 * (2^(2*d:ℕ)/(L.factorial:ℝ)))) := by
  intro U A
  rw [←Finset.length_toList A]
  have h := degree_gate_deep_curvature_abs A.toList
    (fun m n => decide (L ≤ max m.1.1.length n.1.1.length))
    (fun m n R => degreeGateMean (degreeGateDelta m (degreeGateDelta n
      (degreeGateDirectPay T d e p s))) R ∅ a.toReal)
    (2 * (2^(2*d:ℕ)/(L.factorial:ℝ))) (by positivity) (by
      intro m n R hM hB
      have hPerm := degree_gate_mark_remainder_perm A.toList (Finset.nodup_toList _) m n R hM
      rw [Finset.toList_toFinset] at hPerm
      dsimp only
      rw [degree_gate_mean_perm _ hPerm]
      exact degree_gate_raw_deep_coefficient g T hT e he p τ a d L m n s hs
        (of_decide_eq_true hB))
  simpa only [decide_eq_true_eq] using h

theorem degree_gate_raw_factorial_tail (B : ℝ) (c : ℕ) :
    Tendsto (fun d : ℕ => B^d / ((d-c).factorial : ℝ)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat c).mp
  have h := (NormedSpace.expSeries_div_summable ℝ B).tendsto_atTop_zero
  have h' := h.mul_const (B^c)
  simpa only [Nat.add_sub_cancel, pow_add, div_mul_eq_mul_div, zero_mul] using h'

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

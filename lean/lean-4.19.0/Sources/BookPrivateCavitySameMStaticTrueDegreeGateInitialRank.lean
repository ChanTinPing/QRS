module

public import BookPrivateCavitySameMStaticTrueDegreeGateInitialPrune
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.PriorityClockLaw
open MeasureTheory Set
open scoped BigOperators ENNReal Classical
noncomputable section

/-- A numeric disparity bound for two genuine finite uniform-priority
root scans, with no condition on actual accepted histories. -/
theorem degree_gate_physical_initial_rank_tail (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (s : DegreeGateCoverChart) (T : Finset Offer) (hs : degreeGateTyped s T)
    (j d : ℕ) (G H : Finset Edge) (e : Edge) (he : e∈s.graph) (l r : Offer→Bool)
    (hAgree : ∀ u∈(degreeGateLayers T s d).roster,l u=r u)
    (hInit : ∀ u∈(degreeGateLayers T s d).graph,u∈G↔u∈H) :
    let c := degreeGateLayers T s j
    let I := {u : Offer // u∈c.roster}
    let D := rankOutcomeLaw (Fintype.equivFin I).symm
    |prob D (degreeGateRankProbe Subtype.val G e l)-prob D (degreeGateRankProbe Subtype.val H e r)|
      ≤ (T.card:ℝ)*(3*(T.card:ℝ))^d/((d+1).factorial:ℝ) := by
  intro c I D
  let qL := degreeGateRankProbe (I:=I) (n:=Fintype.card I) Subtype.val G e l
  let qR := degreeGateRankProbe (I:=I) (n:=Fintype.card I) Subtype.val H e r
  let q := fun ρ=>decide (qL ρ≠qR ρ)
  apply (degree_gate_prob_difference D qL qR).trans
  rw [show D=rankOutcomeLaw (Fintype.equivFin I).symm from rfl,outcome_prob_eq_clock _ μ]
  have hInclude : rankingEvent ((rankOutcomeLaw (Fintype.equivFin I).symm).outcomes.filter fun ρ=>q ρ=true) ⊆
      {x : I→ℝ | ∃ A : List I,A.Pairwise (fun t u=>x t<x u) ∧
        ¬(e∈degreeGateSetScan l (A.map Subtype.val) G ↔ e∈degreeGateSetScan r (A.map Subtype.val) H)} := by
    intro x hx
    obtain ⟨ρ,hρ⟩ := Set.mem_iUnion.mp hx
    let A:=List.ofFn (fun i=>ρ.1 i)
    have hSort : A.Pairwise (fun t u=>x t<x u) :=
      List.pairwise_ofFn.mpr (show StrictMono (x ∘ ρ.1) from hρ)
    refine ⟨A,hSort,?_⟩
    have hBad : qL ρ.1≠qR ρ.1 := of_decide_eq_true (mem_filter.mp ρ.2).2
    intro hEq
    apply hBad
    apply Bool.eq_iff_iff.mpr
    simpa only [qL,qR,degreeGateRankProbe,A,List.map_ofFn,Function.comp_def,decide_eq_true_eq] using hEq
  have hD := (measure_mono hInclude).trans (degree_gate_physical_initial_tail μ s T hs j d G H e he l r hAgree hInit)
  have hFin : (((T.card*(3*T.card)^d:ℕ):ℝ≥0∞)*((d+1).factorial:ℝ≥0∞)⁻¹)≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero _))
  have hh := ENNReal.toReal_mono hFin hD
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast] at hh
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv] using! hh
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

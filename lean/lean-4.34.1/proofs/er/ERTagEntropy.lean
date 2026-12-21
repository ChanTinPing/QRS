module

public import ERMacroFactory
public import Response.SATGraph.Shannon
@[expose] public section

/-! The public mark contributes exactly one tag entropy per macro. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {X : Type} [Fintype X] (μ : Probe.Law X) {b h : ℕ}

def tags (t : ℕ) := tensor (fun _ : Fin t => μ)

theorem public_entropy (t : ℕ) : entropy (tags μ t) = t * entropy μ := by
  rw [entropy_own]
  calc
    _ = avg (tags μ t) (fun z => ∑ j, -log (μ.w (z j))) := by
      apply avg_congr
      intro z hz
      change 0 < ∏ j, μ.w (z j) at hz
      change -log (∏ j, μ.w (z j)) = _
      rw [Real.log_prod (Finset.prod_ne_zero_iff.mp hz.ne'),sum_neg_distrib]
    _ = ∑ _ : Fin t, entropy μ := by
      rw [avg_finset_sum']
      apply sum_congr rfl
      intro j _
      unfold tags
      rw [tensor_refresh _ j]
      simp only [Function.update_self, avg_const,entropy_own]
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

abbrev Stages (X : Type) (b h : ℕ) :=
  ∀ t : ℕ, (Fin t → X) → Probe.Law (ObservedPairs (t*b) h)

def cost (P : Stages X b h) (t : ℕ) := avg (tags μ t) (fun z => flatCost (P t z))

def observed (P : Stages X b h) (t : ℕ) := joint (tags μ t) (P t)

theorem cost_nonneg (P : Stages X b h) (t : ℕ) : 0 ≤ cost μ P t :=
  Probe.nonneg _ (fun _ => flatCost_nonneg _)

#print axioms public_entropy
end Response.ERLower.Macro

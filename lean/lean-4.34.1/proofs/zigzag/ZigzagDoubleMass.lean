module

public import ZigzagCrossMass
@[expose] public section

/-! Pair mass on the entire graph with a separate private-tag field on
each residue. Only the upper comparison to the envelope is needed. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

theorem double_mass_window {x b : ℕ → ℕ} {zmax ηmax : ℕ → ℝ} {a p : ℝ}
    (h : Peak x b a) (hz : OrderAt x zmax p) (hη : OrderAt x ηmax (-1))
    (pneg : p < 0) (phase : a+p < 6/5) (close : a+2*p < 1) (triple : 2*a+3*p < 2)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (P Q : Finset (Block (x i))) (V V' : Block (x i)) (θ β : ℝ),
      (P : Set (Block (x i))).PairwiseDisjoint id → (Q : Set (Block (x i))).PairwiseDisjoint id →
      (∀ D ∈ P, D.card ≤ b i) → (∀ D ∈ Q, D.card ≤ b i) →
      2*|θ| ≤ ηmax i → 0 ≤ β → 2*β ≤ zmax i →
      log (doubleMass P Q V V' (b i) θ β) ≤
        taggedEffectiveExponent (internal P ∪ internal Q) (crossField V V' θ)
          (crossTag (b:=b i) V V' β) + ε := by
  filter_upwards [taggedEnvelope_formula_window h hz hη pneg phase close triple
    (show (0:ℝ)<2 by norm_num) ep] with i law P Q V V' θ β pd qd pc qc ht hp hb
  have hf (e : Fin (x i) × Fin (x i)) (_ : e ∈ ER.pairs (x i)) :
      |crossField V V' θ e| ≤ ηmax i := by
    exact (abs_add_le ..).trans ((add_le_add (field_size V ht e) (field_size V' ht e)).trans_eq
      (add_halves _))
  have hg (s : Label (x i) (b i)) :
      0 ≤ crossTag V V' β s ∧ 1-exp (-crossTag V V' β s) ≤ zmax i := by
    obtain ⟨hn,hu⟩ := tag_size V hb hp s
    obtain ⟨hn',hu'⟩ := tag_size V' hb hp s
    exact ⟨add_nonneg hn hn',tag_discount ((add_le_add hu hu').trans_eq (add_halves _))⟩
  obtain ⟨le,sz,deg⟩ := twoPlacements_forcing_bounds pd qd pc qc
  obtain ⟨he,hg'⟩ := law _ le sz (2*b i) (by simp) deg _ _ hf hg
  exact (log_le_log (graphMass_pos _ _ _) hg').trans (by linarith only [(abs_le.mp he).2])

#print axioms double_mass_window
end Response.Zigzag.Replica.FibreRepair

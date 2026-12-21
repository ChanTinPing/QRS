module

public import ZigzagProfileFund
public import Response.Zigzag.Slow
@[expose] public section

/-! The full low side of the zigzag up to (but excluding) the
two-layer transition. The choice of matching is made on the exact
observation fibre, with both phase endpoints included. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue FibreRepair
variable {u B M : ℕ → ℕ} {a : ℝ}

theorem low_above (h : Peak u B a) (ha : 1 ≤ a) (ha' : a < 4/3)
    (hm : ∀ᶠ i in atTop, (M i)^2 ≤ u i) :
    Root.Above u B M a := by
  have hgap : max (a-1) 0.2 < 1-a/2 := max_lt (by linarith) (by linarith)
  obtain ⟨v,hv,hv'⟩ := exists_between hgap
  have hv0 := (max_lt_iff.mp hv).2
  obtain ⟨e,he,hp,hs⟩ := Response.Zigzag.slow
    (fun i ε => Witness.LowSetup (u i) (B i) 0.18 v ε ∧ Uniform (u i) (B i) ε)
    (fun ε hε => (Witness.low_setup h ha'.le (by linarith) (by linarith) (by linarith)
      hε).and (uniform h ha hε))
  have he' := he.const_mul 6
  rw [mul_zero] at he'
  have hd := Distance.exceptional_rare h ha'.le
  refine above_funded h ha ha' hm
    (max_lt (max_lt_iff.mp hv).1 (by linarith)) hv' he'
    (Eventually.of_forall fun i => mul_nonneg (by norm_num) (hp i).le) _ hd ?_
  filter_upwards [hs,tiny_layer h hm] with i hi hm' G hg k hk q hq hP
  obtain ⟨I,fi,A,c,z,hc,h1,h2,h3⟩ := fund hi.1 hi.2 hm' hg k hk q hq hP
  exact ⟨I,fi,A,c,z,hc,h1,h2,h3.trans (by linarith only [hi.1.ready.loss])⟩

theorem above_comparison
    (critical : ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
      Tendsto (phase ∘ u) atTop (𝓝 (1/3)) →
      Root.Above u (fun i => cap (u i)-1) (Root.layer u (1+(1/3))) (1+(1/3))) :
    AboveComparison := by
  constructor
  · intro v hv p hp ht
    rcases hp.2.eq_or_lt with hq|hq
    · subst p
      exact critical v hv ht
    exact low_above (peak_previous hv ht) (by linarith [hp.1]) (by linarith)
      (Root.layer_fit v _)
  intro v hv ht
  exact low_above (High.peak hv ht) le_rfl (by norm_num) (Eventually.of_forall (by simp))

#print axioms low_above
#print axioms above_comparison
end Response.Zigzag.Replica.Profile

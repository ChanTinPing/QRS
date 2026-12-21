module

public import ZigzagPosMomCountLaw
@[expose] public section

/-! Uniform one-sided comparison of count tails under the normalized
single and pair-envelope laws, including the unweighted graph. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b : ℕ → ℕ} {δ s ε : ℝ} {Z Θ : ℕ → ℝ}

theorem fit_one (h : Peak x b (1+δ)) (hz : OrderAt x Z (-δ)) (he : OrderAt x Θ (-1))
    (lo : 1/3 < δ) (hi : δ < 1) (sn : 0 ≤ s) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (env : Bool) (m : Mark (x i) (b i)) (hb : 3 ≤ b i),
      Layout env m.forced m.field m.tag (Z i) (Θ i) →
        |(graphLaw env m hb).ev (test s)-target s| ≤ ε := by
  rcases sn.eq_or_lt with rfl|sp
  · filter_upwards with i env m hb _
    have e : test 0 = (fun _ => 1) := by funext y; simp [test]
    rw [e,Law.unit]
    norm_num [target]
    exact ep.le
  obtain ⟨u,up,uc⟩ := Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt
    (x:=s^2/2)) ε ep
  filter_upwards [rawMass_window h hz he lo hi sp (show 0 < u/2 by positivity)] with i r env m hb hm
  rw [graphLaw_test]
  unfold target
  rw [← Real.dist_eq]
  exact (uc (by rw [Real.dist_eq];exact (r env _ _ _ hm).trans_lt (by linarith))).le

theorem fit_all (h : Peak x b (1+δ)) (hz : OrderAt x Z (-δ)) (he : OrderAt x Θ (-1))
    (lo : 1/3 < δ) (hi : δ < 1) (S : Finset ℝ) (sn : ∀ t ∈ S, 0 ≤ t) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (env : Bool) (m : Mark (x i) (b i)) (hb : 3 ≤ b i),
      Layout env m.forced m.field m.tag (Z i) (Θ i) → Fits (graphLaw env m hb) S ε := by
  have a := eventually_all_finset S |>.mpr (fun t ht => fit_one h hz he lo hi (sn t ht) ep)
  filter_upwards [a] with i r env m hb hm t ht
  exact r t ht env m hb hm

theorem compare_laws (h : Peak x b (1+δ)) (hz : OrderAt x Z (-δ)) (he : OrderAt x Θ (-1))
    (lo : 1/3 < δ) (hi : δ < 1) (z : ℝ) {η : ℝ} (gap : 0 < η) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (e d : Bool) (m k : Mark (x i) (b i)) (hb : 3 ≤ b i),
      Layout e m.forced m.field m.tag (Z i) (Θ i) →
      Layout d k.forced k.field k.tag (Z i) (Θ i) →
      (graphLaw e m hb).ev (step (z+η)) ≤ (graphLaw d k hb).ev (step (z-η)) + ε := by
  obtain ⟨S,s,u,up,r⟩ := shifted_event z gap ep
  filter_upwards [fit_all h hz he lo hi S s up] with i w e d m k hb hm hk
  exact r _ _ (w e m hb hm) (w d k hb hk)

#print axioms compare_laws
end CountGate

end Response.Zigzag.Replica.FibreRepair

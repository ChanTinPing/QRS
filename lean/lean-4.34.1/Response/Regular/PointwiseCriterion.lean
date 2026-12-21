module

public import Response.Regular.CappedLimit
public import Response.Regular.PointwiseSum
public import Response.Regular.UniformWordCosts
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

/-- An expansion certificate with two inequalities per label. Both the
derivative and the endpoint use the actual capped conditional test. -/
def PointwiseCriterion (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p η t A : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    (∀ a b, H a b = H b a) →
    (∀ i j : C, fiber centres ν (some i,some j) ≤ η/((Fintype.card C:ℝ)-1)) →
    let K := tensor (C:=C) (q p (Fintype.card C)) p
    (∑ x, cost (ν x) (pairedLaw p x)) ≤
      ((d+1:ℕ):ℝ)/2 * ∑ a, ∑ b, cost (H a b) (productTable K (pairPort p) a b) →
    let M := cappedTable H K t
    let T := budgetFactor M H K (pairPort p) (tinyRow H)
    let F := starPath (centres (d:=d)) wordPorts (pairedLaw p) T
    let E := rowError H K
    let V := basicSize (squarePrice p H) E
    let k := (Fintype.card C:ℝ)
    PointwiseBounds k A ((d+1:ℕ):ℝ) t (fiber centres ν)
      (fiber (centres (d:=d)) (pairedLaw p)) E V (maskSize (reciprocalRoot k) V)
      (fun a => F a 1) (fun a => deriv (F a) 0) →
    ν = pairedLaw p

theorem pointwise_criterion {C : Type*} [Fintype C] [DecidableEq C] {k d : ℕ} {p η t A : ℝ}
    (card : Fintype.card C = k) (hk : 1 ≤ (k:ℝ))
    (ht : 0 < t) (hb : t ≤ 1/2) (hc : 0 ≤ A)
    (words : WordCosts C d p)
    (capped : CappedCriterion C d p η t)
    (small : localPrice (reciprocalRoot k) (derivativeBase A k)
      (derivativeCap A k) (remainderScale A k) ≤ t/24) :
    PointwiseCriterion C d p η t A := by
  subst k
  intro ν H law pos c sym cutoff K feasible M T F E V k point
  obtain ⟨_,endpoints,center,strict⟩ := capped ν H law pos c sym cutoff feasible
  obtain ⟨rn,mn,soft,errors,b⟩ := words ν H law pos c feasible
  apply strict
  unfold budgetEstimate
  simp_rw [endpoints]
  exact pointwise_sum ht hb (Nat.cast_nonneg _)
    (show 0 ≤ gapEnergy H K from Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hk hc rn mn soft errors b small (fun a => F a 1) (fun a => deriv (F a) 0) center point

theorem uniform_pointwise (C : ℝ) {η t A : ℝ} (he : 0 < η) (e : η ≤ 1/1000000)
    (ht : 0 < t) (hb : t ≤ 1/2) (hc : 0 ≤ A) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → PointwiseCriterion (Fin k) n p η t A := by
  filter_upwards [uniform_capped C he e ht hb,uniform_word_costs C,
    (price_vanishes A).eventually (gt_mem_nhds (show 0 < t/24 by positivity)),
    eventually_ge_atTop 1] with k cap words u h
  intro n p l b x
  exact pointwise_criterion (Fintype.card_fin _) (by exact_mod_cast h)
    ht hb hc (words n p l b x) (cap n p l b x) u.le

end Response.Regular

module

public import Response.Regular.UniformDerivative
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

/-- Only the endpoint remainder remains as a local hypothesis.
The derivative estimate is supplied by uniform_derivative. -/
def RemainderCriterion (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p η t A : ℝ) : Prop :=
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
    let z := reciprocalRoot k
    let W := maskSize z V
    let D := centreCost (fiber centres ν) (fiber (centres (d:=d)) (pairedLaw p))
    (∀ a, 0 < fiber centres ν a →
      log (F a 1) - deriv (F a) 0 ≤
        ((d+1:ℕ):ℝ)*t/48 * E a + k*D/64 * softRow a +
        remainderScale A k*((softRow a+z^2)*(V a)^2 + z^2*V a*W a + z^4*(W a)^2)) →
    ν = pairedLaw p

theorem uniform_remainder (C : ℝ) {η t A : ℝ} (he : 0 < η) (e : η ≤ 1/1000000)
    (ht : 0 < t) (hb : t ≤ 1/2) (ha : 20000000 ≤ A) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → RemainderCriterion (Fin k) n p η t A := by
  filter_upwards [uniform_pointwise C he e ht hb (show 0 ≤ A by linarith),
    uniform_derivative C ht hb ha] with k result first
  intro n p l b x ν H law pos c sym cutoff K feasible M T F E V k' z W D rem
  exact result n p l b x ν H law pos c sym cutoff feasible
    ⟨first n p l b x ν H law pos c sym,rem⟩

end Response.Regular

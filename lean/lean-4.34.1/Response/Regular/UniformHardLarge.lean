module

public import Response.Regular.UnitDerivative
public import Response.Regular.BoundedSizes
public import Response.Regular.UniformHardLog
public import Response.Regular.PenaltySmall
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem uniform_hard_large (C : ℝ) {η t : ℝ} (tiny : η ≤ 1/10^13)
    (ht : 0 < t) (hb : t ≤ 1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, ∀ p : ℝ, |(d:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k d = Y p k d →
      ∀ (ν : TwoWords (Fin k) d → ℝ) (H : Labels (Fin k) → Labels (Fin k) → ℝ),
      PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
      (∀ a b, H a b = H b a) →
      (∀ i j, fiber centres ν (some i,some j) ≤ η/((k:ℝ)-1)) →
      let K := Fintype.card (Fin k)
      let J := tensor (C:=Fin k) (q p K) p
      let T := budgetFactor (cappedTable H J t) H J (pairPort p) (tinyRow H)
      let F := starPath (centres (d:=d)) wordPorts (pairedLaw p) T
      ∀ a, 0 < fiber centres ν a → hardPair a = true →
        (1/10^20)/(k:ℝ) ≤ rowError H J a →
        log (F a 1) - deriv (F a) 0 ≤ ((d+1:ℕ):ℝ)*t/48 * rowError H J a := by
  filter_upwards [uniform_hard_log C tiny ht hb,uniform_penalty C ht hb,
    uniform_selected C ht hb,uniform_scale_data C,
    uniform_derivative C ht hb (le_refl 20000000),
    uniform_unit_derivative 20000000 (by norm_num)] with k result pen sel sc dif un
  intro d p win band fp ν H law pos c sym cut K J T F a ha hard large
  let M := slotDiscount K d t
  have ep := result d p win band fp ν H law pos c sym cut a ha hard
  have k' : K = k := Fintype.card_fin k
  have e := pen d win (rowError H J a) large
  have e' : endpointPenalty K ((d+1:ℕ):ℝ) M (rowError H J a) + 1 ≤
      ((d+1:ℕ):ℝ)*t/48 * rowError H J a := by unfold M; rw [k']; exact e
  obtain ⟨s,_,r,_⟩ := sel d p win band fp ν H law pos c sym
  obtain ⟨b,v,w⟩ := bounded_sizes H s r (sc d p win band).2.1 a
  have h := dif d p win band fp ν H law pos c sym a
  have u : |deriv (F a) 0| ≤ 1 := by
    have un' : ∀ x V W e : ℝ, V ≤ 3 → W ≤ 12 → e ≤ 3 →
        |x| ≤ derivativeBase 20000000 K * reciprocalRoot K * V +
          derivativeBase 20000000 K * (reciprocalRoot K)^2 * W + derivativeCap 20000000 K*e →
          |x| ≤ 1 := by rw [k']; exact un
    exact un' _ _ _ _ v w b h
  refine le_trans ?_ e'
  change log (F a 1) ≤ endpointPenalty K ((d+1:ℕ):ℝ) M (rowError H J a) at ep
  linarith only [ep,(abs_le.mp u).1]

end Response.Regular

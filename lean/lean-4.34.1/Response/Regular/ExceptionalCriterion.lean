module

public import Response.Regular.UniformHardLarge
public import Response.Regular.UniformRegularLocal
public import Response.Regular.RemainderCriterion
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def ExceptionalCriterion (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p η t A : ℝ) : Prop :=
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
    (∀ a, 0 < fiber centres ν a → hardPair a = false →
      (∃ x ∈ Set.Icc (0:ℝ) 1, ¬ RegularInput a (bareInput p T a x)
        ((1-1/1000000)/k) ((1/10^9)/k)) →
      log (F a 1) - deriv (F a) 0 ≤
        ((d+1:ℕ):ℝ)*t/48 * E a + k*D/64 * softRow a +
        remainderScale A k*((softRow a+z^2)*(V a)^2 + z^2*V a*W a + z^4*(W a)^2)) →
    ν = pairedLaw p

theorem uniform_exceptional (C : ℝ) {η t A : ℝ} (he : 0 < η) (e : η ≤ 1/10^13)
    (ht : 0 < t) (hb : t ≤ 1/2) (ha : 20000000 ≤ A) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      (1-k*p)*Z p k n = Y p k n → ExceptionalCriterion (Fin k) n p η t A := by
  filter_upwards [uniform_remainder C he (by linarith : η ≤ 1/1000000) ht hb ha,
    uniform_regular_local C (by linarith : 1 ≤ A) ht hb,
    uniform_hard_large C e ht hb,uniform_hard_rows C e ht hb,uniform_word_costs C]
    with k base localR big small prices
  intro n p win band fp ν H law pos c sym cut J feasible M T F E V k' z W D rem
  refine base n p win band fp ν H law pos c sym cut feasible ?_
  intro a h
  have mask : ∀ i j, fiber centres ν (some i,some j) ≤ η/((k:ℝ)-1) := by simpa using cut
  have cost := prices n p win band fp ν H law pos c feasible
  have d0 : 0 ≤ D := Finset.sum_nonneg (fun b _ => cost_nonneg (cost.1 b) (cost.2.1 b))
  have k0 : 0 ≤ k' := Nat.cast_nonneg _
  have e0 : 0 ≤ E a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have z0 : 0 ≤ z := by unfold z reciprocalRoot; positivity
  have v0 (i) : 0 ≤ V i := sqrt_nonneg _
  have w0 : 0 ≤ W a := add_nonneg (add_nonneg (add_nonneg (v0 _) (v0 _)) (v0 _))
    (mul_nonneg z0 (v0 _))
  have s0 : 0 ≤ softRow a := by unfold softRow; split <;> norm_num
  have a0 : 0 < A := by linarith
  have b0 : 0 ≤ remainderScale A k' := mul_nonneg a0.le (exp_pos _).le
  have v := v0 a
  by_cases regular : ∀ x ∈ Set.Icc (0:ℝ) 1, RegularInput a (bareInput p T a x)
      ((1-1/1000000)/(k:ℝ)) ((1/10^9)/(k:ℝ))
  · exact le_add_of_nonneg_of_le (by positivity)
      (localR n p win band fp ν H law pos c sym a h regular)
  by_cases hard : hardPair a = true
  · have large : (1/10^20)/(k:ℝ) ≤ E a :=
      le_of_not_ge (fun l => regular ((small n p win band fp ν H law pos c sym mask a hard).1 l))
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (big n p win band fp ν H law pos c sym mask a h hard large) (by positivity)) (by positivity)
  · push Not at regular
    apply rem a h (Bool.eq_false_iff.mpr hard)
    rw [show k' = (k:ℝ) by unfold k'; rw [Fintype.card_fin]]
    exact regular

end Response.Regular

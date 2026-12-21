module

public import Response.Regular.FullNormalizer
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {H : Labels C → Labels C → ℝ}
variable {p q t : ℝ} {μ : Labels C → ℝ}

theorem test_caps (hp : 0 ≤ p) (hl : p < 1) (hq : 1/2 ≤ q)
    (ht : 0 < t) (hb : t ≤ 1/2) (unit : ∑ a, out H a = 1) :
    let k := (Fintype.card C:ℝ)
    let P := softCut (Fintype.card C)
    let J := tensor (C:=C) q p
    16 ≤ k → 16/k ≤ P →
    PortSupport H J μ →
    (∀ a b, CapReady (H a b) (productTable J (out H) a b) (out H a*P) (out H b*P)) →
    (∀ a b, J a b ≤ 2) →
    (∀ i, (∑ j, out H (i,j)) ≤ 2/k) →
    (∀ i, (∑ j, out H (j,i)) ≤ 2/k) →
    (∀ a, hardPair a = true → 1/k^40 ≤ out H a → ∀ i,
      (∑ j, H a (i,j)) ≤ 129/k * out H a ∧ (∑ j, H a (j,i)) ≤ 129/k * out H a) →
    TestCaps (budgetFactor (cappedTable H J t) H J μ (tinyRow H)) J μ (160*P/t) := by
  intro k P J hk cut s c jh rows cols empirical
  have h : 0 < k := by linarith
  have p' : 0 < k-1 := by linarith
  have m : 2/k ≤ 1/8 := (div_le_iff₀ h).mpr (by linarith)
  have pn : 0 ≤ P := le_trans (by positivity) cut
  have n (a) (u : tinyRow H a = false) : 1/k^40 ≤ out H a := by
    exact le_trans (one_div_le_one_div_of_le (by positivity : 0 < (k-1)^40)
      (pow_le_pow_left₀ p'.le (sub_le_self k (by norm_num)) 40))
      (le_of_not_gt (of_decide_eq_false u))
  have pos (a) (u : tinyRow H a = false) := lt_of_lt_of_le (by positivity : 0 < 1/k^40) (n a u)
  have norm (a) := full_normalizer hp hl hq ht hb unit
    (fun i => (rows i).trans m) (fun i => (cols i).trans m) a (pos a) s c
  have g := capped_budget ht hb s.sym s.js c
  constructor
  · exact fun a b => mul_nonneg (mul_nonneg (s.jp a b) (s.mp b).le)
      (div_nonneg (budget_nonneg s g a b) (le_trans (by positivity) (norm a)))
  intro a i
  constructor
  · exact test_line (fun j => (some i,j)) a ht P pn (norm a)
      (raw_hard_line s ht hb c a (pos a) _ (fun _ => rfl) (jh a) h cut (rows _)
        (fun e u => (empirical a e (n a u) _).1))
  · exact test_line (fun j => (j,some i)) a ht P pn (norm a)
      (raw_hard_line s ht hb c a (pos a) _ (fun _ => rfl) (jh a) h cut (cols _)
        (fun e u => (empirical a e (n a u) _).2))

end Response.Regular

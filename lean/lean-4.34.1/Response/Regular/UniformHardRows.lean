module

public import Response.Regular.HardInputRows
public import Response.Regular.UniformSelected
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

theorem uniform_hard_rows (C : ℝ) {η t : ℝ} (tiny : η ≤ 1/10^13)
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
      ∀ a, hardPair a = true →
      let e := rowError H J a
      let g := fun x => letterBase p a x*T a x
      (e ≤ (1/10^20)/(k:ℝ) → ∀ z ∈ Set.Icc (0:ℝ) 1,
        RegularInput a (bareInput p T a z) ((1-1/1000000)/(k:ℝ)) ((1/10^9)/(k:ℝ))) ∧
      (scarce a g k:ℝ) ≤ 128000*k*e := by
  filter_upwards [uniform_selected C ht hb,eventually_ge_atTop (10^15:ℕ)] with k result hk
  intro d p win band fp ν H law pos c sym cut K J T a hard
  obtain ⟨s,_,r,_⟩ := result d p win band fp ν H law pos c sym
  have h : 10^15 ≤ (Fintype.card (Fin k):ℝ) := by rw [Fintype.card_fin]; exact_mod_cast hk
  have m := hard_input_rows h ht hb law pos tiny (by simpa using cut) s r a hard
  dsimp only at m ⊢
  rw [Fintype.card_fin] at m
  unfold T J K
  rw [Fintype.card_fin]
  exact m

end Response.Regular

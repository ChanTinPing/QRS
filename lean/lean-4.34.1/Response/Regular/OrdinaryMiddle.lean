module

public import Response.Regular.MiddleTypes
public import Response.Regular.PolynomialPayment
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular

def measuredOverlap {V C : Type} [Fintype V] [DecidableEq C] (k : ℝ) (a : V → C × C)
    (i j : C) := k * ((histogram a (i,j):ℝ)/Fintype.card V)

theorem ordinary_middle {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ d, MiddleBand k d →
      ∃ n : ℕ, ∀ᶠ N : ℕ in atTop,
        ∀ {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
        (v : I × Bool → V) (s : Finset (V → Fin k × Fin k)), Fintype.card V = N →
        (∀ x, histogram v x = d) →
        (∀ a ∈ s, AlmostUnit (measuredOverlap k a) n ∧ MiddleCase δ (measuredOverlap k a)) →
        pairCount v s 0 ≤ exp (N * (0.62/k)) := by
  filter_upwards [all_middle_types hδ hu ht,eventually_ge_atTop (1:ℕ)] with k result hk
  intro d win
  obtain ⟨n,good⟩ := result d win
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  have gap : 0.61/k < (0.62:ℝ)/k := (div_lt_div_iff_of_pos_right h).mpr (by norm_num)
  refine ⟨n,?_⟩
  filter_upwards [polynomial_payment gap (k*k) d,eventually_ge_atTop (1:ℕ)] with N u ln
  intro V I _ _ _ _ v s card reg typ
  subst N
  have r : 0 < (Fintype.card V:ℝ) := by exact_mod_cast ln
  refine le_trans (good v s reg ?_) u
  intro a ha
  let w := fun b => (histogram a b:ℝ)/Fintype.card V
  have unit : ∑ b, w b = 1 := by
    unfold w
    rw [← sum_div,← Nat.cast_sum,Profile.total,div_self r.ne']
  let p : Probe.Law (Fin k × Fin k) := ⟨w,fun i => by unfold w; positivity,unit⟩
  refine ⟨p,?_,typ a ha⟩
  intro x
  exact (mul_div_cancel₀ (histogram a x:ℝ) r.ne').symm

end Response.Regular

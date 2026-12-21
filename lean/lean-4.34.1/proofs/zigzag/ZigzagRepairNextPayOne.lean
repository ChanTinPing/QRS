module

public import ZigzagPlacementWindow
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

open Filter
variable {V U : Block n} {P : Finset (Block n)} {z : ℝ} {c : ℕ}

theorem contact_window {u b : ℕ → ℕ} (h : Peak u b (4/3)) :
    ∀ᶠ i in atTop, ∀ (V U : Block (u i)) (P : Finset (Block (u i))) (k : ℕ),
      P ∈ parts V (b i) k → 949*u i ≤ 1000*V.card → U.card = b i → b i < V.card →
      (∑ σ ∈ (univ.filter fun σ : Equiv.Perm V => 1 ≤ internalCount U P σ),
        (2:ℝ)^internalCount U P σ) ≤ V.card.factorial * (u i:ℝ)^(-(0.9:ℝ)) := by
  have base := OrderAt.base h.large
  let a := max (-1:ℝ) (1/5-4/3)+0.04
  have size := base.power a
  have sm := size.smaller (OrderAt.fixed h.large (by norm_num : (0:ℝ) < 1/2))
    h.large (by norm_num [a,max_def])
  have lim := (((OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)).mul (h.small.nat 2)).mul size).smaller
    (base.power (-0.9)) h.large (by norm_num [a,max_def])
  filter_upwards [placementActivity_window h (by norm_num : (0:ℝ) < 0.04),sm,lim]
    with i cost half goal V U P k hp hv hu lt
  have bound : placementActivity V U P ≤ (u i:ℝ)^a := cost V U P k hp hv hu
  have pay := placement_moment U (by rwa [hu] : U.card < V.card) hp (bound.trans half.le)
  have num : (U.card.choose 2:ℝ) ≤ (b i:ℝ)^2 := by
    rw [hu]
    exact_mod_cast Nat.choose_le_pow (b i) 2
  have tt : 4*(U.card.choose 2:ℝ)*placementActivity V U P ≤ (u i:ℝ)^(-(0.9:ℝ)) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left num (by norm_num)) bound
      (placementActivity_nonneg _ _ _) (by positivity)).trans goal.le
  have endp := (div_le_iff₀ (by positivity : 0 < (V.card.factorial:ℝ))).mp (pay.trans tt)
  rw [mul_comm _ (V.card.factorial:ℝ)] at endp
  refine le_trans ?_ endp
  rw [sum_filter]
  refine sum_le_sum fun σ _ => ?_
  split
  · rename_i hl
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hl)
  · positivity


end Response.Zigzag.Replica.FibreRepair

module

public import Response.Regular.ResidualScalar
public import Response.Regular.ResidualTail
@[expose] public section

open Real Filter Topology Equiv Finset Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

def isolatedFloor (k N : ℕ) := ⌊0.488 * (N:ℝ)/k⌋₊

theorem floor_budget {k N : ℕ} {s : ℝ} (h : 0.49 * (N:ℝ)/k ≤ s) :
    (isolatedFloor k N:ℝ) + 2*(0.001*N/k) ≤ s := by
  refine le_trans ?_ h
  have t := Nat.floor_le (show 0 ≤ 0.488 * (N:ℝ)/k by positivity)
  unfold isolatedFloor
  exact (add_le_add t le_rfl).trans_eq (by ring)

theorem isolated_bound (C : ℝ) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.001) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, ∀ p : ℝ, |(n:ℝ)-2*k*log k| ≤ C*log k →
      p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      ∀ g : FixedInput (Fin k) n p, ∀ η, exp η-1 ≤ δ/2 →
      ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (P : StarProfile V E g η) (φ : E × Bool ≃ V × Fin (n+1)) (x : StarTape V (Fin k) (n+1)),
        Fintype.card V = N → x ∈ typeSet V P.t →
        (((pairs φ x).filter fun σ => (isolated φ σ x).card < isolatedFloor k N).card:ℝ) ≤
          (4000*k/N) * (pairs φ x).card := by
  filter_upwards [scales C,Twin.limits C hd,eventually_gt_atTop (0:ℕ)] with k r l hk
  intro n p win input g η small
  have y := r n p win input
  have z := l n p win input
  have f := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (floor_pos g η)
  filter_upwards [f.eventually (eventually_gt_atTop 1),eventually_gt_atTop (0:ℕ)]
    with N large pos
  intro V E _ _ _ _ P φ x card typ
  subst N
  have floor := wild_floor P typ φ
  rw [Fintype.card_fin] at floor
  have count : 1 < (wilds x).card := by exact_mod_cast large.trans_le floor
  have soft := (Twin.centre_bounds P typ pos z hu small).2.2
  rw [lineMass,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (k:ℝ)] at soft
  have hits := hits_cap P typ pos
  rw [Fintype.card_fin] at hits
  have u := isolated_tail φ x (P.live typ) count
    (by positivity : 0 < 0.001 * Fintype.card V / (k:ℝ)) hits
    (by rw [Fintype.card_fin]; exact scalar g (by linarith only [hu,small,add_one_le_exp η]) y (by positivity) floor)
    (floor_budget (k:=k) (N:=Fintype.card V) ((div_le_iff₀ (by positivity)).mpr soft))
  exact u.trans_eq (by congr 1; field_simp; ring)

end Response.Regular.Residual

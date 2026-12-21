module

public import ZigzagTopVariation
public import Response.Zigzag.Location
@[expose] public section

/-! A positive, absolute fraction of the tilted mass lies in the largest
permitted class. This uses the cap *minus one*. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt

theorem last_lower {a : ℕ} {y : ℝ} (ha : 50 ≤ a) (hg : gap a y ≤ 12) :
    floorPrice ≤ p a y (a-1) := by
  obtain ⟨i,hi,hp⟩ := Tilt.high ha hg
  have he (k : ℕ) (hk : i+k ≤ a) : beta^k * (1/48) ≤ p a y (i+k) := by
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      rw [pow_succ',mul_assoc,← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) beta_pos.le).trans
        (promote ha hi hp _ (by omega))
  have hl := mem_Ico.mp hi
  have ht := he (a-1-i) (by omega)
  rw [Nat.add_sub_of_le (show i ≤ a-1 by omega)] at ht
  unfold floorPrice
  rw [div_eq_mul_one_div]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one beta_pos.le
    (by norm_num [beta]) (by omega : a-1-i ≤ 24)) (by norm_num)) ht

theorem top_bounds {n a : ℕ} {K : ℝ} (hk : Bracket n a K) :
    K*floorPrice ≤ topCount n a K 0 ∧ topCount n a K 0 ≤ K := by
  have ha := hk.size
  have h2 : 2 ≤ a := by omega
  have h := (gap_eq h2 (stationary hk (q:=0) (by simp))).le.trans
    (hk.room (q:=0) (by simp)).2.2.2.2
  unfold topCount
  simp only [J,Nat.cast_zero,sub_zero] at h ⊢
  exact ⟨mul_le_mul_of_nonneg_left (last_lower ha h) hk.pos.le,
    mul_le_of_le_one_right hk.pos.le (topProb_le h2 _)⟩

theorem top_scale {u A : ℕ → ℕ} {K : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (hs : OrderAt u K 1)
    (hk : ∀ᶠ i in atTop, Bracket (u i) (A i) (K i)) :
    OrderAt u (fun i => topCount (u i) (A i) (K i) 0) 1 := by
  have hf := hs.mul (OrderAt.fixed hu floor_pos)
  rw [add_zero] at hf
  exact Root.sandwich_order hf hs hu (hk.mono fun _ h => top_bounds h)

#print axioms top_scale
end Response.Zigzag.Replica.MenuAnchor

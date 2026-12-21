module

public import Response.Regular.StarPinMoment
public import Response.Regular.CentreMargins
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}

def missingDegree {C : Type*} : Option C → ℕ
  | none => 2
  | some _ => 0

def pairDegree {C : Type*} (a : Labels C) := missingDegree a.1 + missingDegree a.2

omit [DecidableEq C] in
theorem source_scale_bound (a : Option C) (hp : p < 1) :
    let k := (Fintype.card C:ℝ)
    0 < k → 1/2 ≤ k*Z p (Fintype.card C) d → k^2*(1-p)^d ≤ 2 →
    0 ≤ sourceScale p d a ∧ sourceScale p d a ≤ 4*k^(missingDegree a)/k := by
  intro k hk z h
  have n : 0 < Z p (Fintype.card C) d := pos_of_mul_pos_right (by linarith : 0 < k*Z p
    (Fintype.card C) d) hk.le
  have e : 0 < 1-p := sub_pos.mpr hp
  unfold sourceScale
  constructor
  · apply div_nonneg _ n.le
    cases a <;> simp only [rowScale] <;> positivity
  rw [div_le_div_iff₀ n hk]
  cases a with
  | none =>
    simp only [rowScale,one_pow,missingDegree]
    linarith only [mul_le_mul_of_nonneg_left z hk.le,hk]
  | some c =>
    simp only [rowScale,missingDegree,pow_zero]
    rw [← mul_le_mul_iff_right₀ hk]
    linarith only [h,z]

theorem pin_scale_bound (a : Labels C) (hp : p < 1)
    (bl : Balanced (Fintype.card C) (d+1) p) :
    let k := (Fintype.card C:ℝ)
    0 < k → 1/2 ≤ k*Z p (Fintype.card C) (d+1) → k^2*(1-p)^(d+1) ≤ 2 →
    0 ≤ pinScale p d a ∧ pinScale p d a ≤ 512*k^(pairDegree a) := by
  intro k hk z h
  have n : 0 < Z p (Fintype.card C) (d+1) :=
    pos_of_mul_pos_right (by linarith : 0 < k*Z p (Fintype.card C) (d+1)) hk.le
  have m := centre_floor hk bl n a
  have u := source_scale_bound a.1 hp hk z h
  have v := source_scale_bound a.2 hp hk z h
  unfold pinScale pairScale pairDegree
  constructor
  · exact div_nonneg (mul_nonneg u.1 v.1) (le_trans (by positivity) m)
  · refine (div_le_div₀ (by positivity) (mul_le_mul u.2 v.2 v.1 (u.1.trans u.2))
      (by positivity) m).trans_eq ?_
    rw [pow_add]
    unfold k at hk ⊢
    field_simp
    ring

end Response.Regular

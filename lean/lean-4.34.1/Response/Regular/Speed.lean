module

public import Response.Regular.Gaps
public import Response.Regular.Bracket
@[expose] public section

noncomputable section
namespace Response.Regular

def speed (p : ℝ) (j : ℕ) := (j:ℝ)*(1-2*p)^(j-1)

theorem speed_succ (p : ℝ) (j : ℕ) :
    speed p (j+1) = (1-2*p)*speed p j + (1-2*p)^j := by
  cases j with
  | zero => simp [speed]
  | succ j =>
    simp only [speed,Nat.cast_succ,Nat.succ_sub_one,pow_succ]
    ring

/-- A finite difference estimate obtained by coupling the two occupancy
recursions. The upper bound uses the lower hard-colour mass. -/
theorem lipschitz_Y {p q : ℝ} (hp : 0 ≤ p) (pq : p ≤ q) (r j : ℕ) (cap : r*q ≤ 1) :
    Y p r j - Y q r j ≤ (q-p)*r*(r-1:ℝ)*speed p j := by
  induction j generalizing r with
  | zero =>
    match r with
    | 0 | 1 | _+2 => simp [Y,Z,hit,speed]
  | succ j ih =>
    cases r with
    | zero => simp [Y,Z,hit]
    | succ r =>
      rw [evolves_Y p r j,evolves_Y q r j,speed_succ]
      have a := ih _ cap
      rw [Nat.cast_succ] at cap
      have b := ih r (by nlinarith)
      have c := gap_Y (hp.trans pq) r j cap
      have g : colourGap (Y q) r j ≤ r*(1-2*p)^j := by
        cases r with
        | zero => simpa using c
        | succ r =>
          rw [Nat.cast_succ] at cap
          exact c.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by nlinarith [Nat.cast_nonneg (α:=ℝ) r])
              (by linarith : 1-2*q ≤ 1-2*p) j) (by positivity))
      unfold colourGap at g
      rw [Nat.cast_succ] at a ⊢
      have h : 0 ≤ 1-(r+1:ℝ)*p := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left a h,
        mul_le_mul_of_nonneg_left b (show 0 ≤ (r+1:ℝ)*p by positivity),
        mul_le_mul_of_nonneg_left g (mul_nonneg (show 0 ≤ (r+1:ℝ) by positivity)
          (sub_nonneg.mpr pq))]

theorem speed_anti {p q : ℝ} (pq : p ≤ q) (hq : 2*q ≤ 1) (j : ℕ) :
    speed q j ≤ speed p j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hq)
    (by linarith : 1-2*q ≤ 1-2*p) _) (by positivity)

/-- A strict finite separation test on a whole interval. -/
theorem fixed_strict {r j : ℕ} (hr : 2 ≤ r) {l h : ℝ} (lp : 0 < l) (cap : r*h ≤ 1)
    (slope : (r-1:ℝ)*speed l j < term₁ h r j-term₂ h r j)
    {p q : ℝ} (pl : l ≤ p) (pq : p < q) (qh : q ≤ h) :
    (1-r*q)*Z q r j-Y q r j < (1-r*p)*Z p r j-Y p r j := by
  have rp : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have pp := lp.trans_le pl
  have hp := (pp.trans pq).le.trans qh
  have qc := (mul_le_mul_of_nonneg_left qh (Nat.cast_nonneg r)).trans cap
  have b := (mul_le_mul_of_nonneg_left (speed_anti pl (by nlinarith) j)
    (show 0 ≤ (r-1:ℝ) by linarith)).trans_lt
    (slope.trans_le ((Z_bounds hp r j cap).1.trans (anti_Z (pp.trans pq).le qh r j cap)))
  have u := lipschitz_Y pp.le pq.le r j qc
  have v := anti_Z pp.le pq.le r j qc
  linarith only [u,mul_lt_mul_of_pos_left b (mul_pos (sub_pos.mpr pq)
    (show 0 < (r:ℝ) by linarith)),
    mul_le_mul_of_nonneg_left v (show 0 ≤ 1-r*p by nlinarith)]

theorem unique_bracket {r j : ℕ} (hr : 2 ≤ r) {l h : ℝ} (lp : 0 < l)
    (order : l ≤ h) (cap : r*h ≤ 1)
    (lo : term₂ l r j ≤ (1-r*l)*(term₁ l r j-term₂ l r j))
    (hi : (1-r*h)*term₁ h r j ≤ term₂ h r j-2*term₃ h r j)
    (slope : (r-1:ℝ)*speed l j < term₁ h r j-term₂ h r j) :
    ∃! p : ℝ, p ∈ Set.Icc l h ∧ 0 < Z p r j ∧ (1-r*p)*Z p r j = Y p r j := by
  obtain ⟨p,m,e⟩ := root_bracket r j lp order cap lo hi
  have rp : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have pl := lp.trans_le m.1
  have hh := pl.le.trans m.2
  have z : 0 ≤ (r-1:ℝ)*speed l j := by
    have a : 0 ≤ (r-1:ℝ) := by linarith
    have b : 0 ≤ 1-2*l := by nlinarith
    unfold speed
    positivity
  have pos := (z.trans_lt slope).trans_le ((Z_bounds hh r j cap).1.trans
    (anti_Z pl.le m.2 r j cap))
  refine ⟨p,⟨m,pos,e⟩,?_⟩
  rintro q ⟨n,_,u⟩
  rcases lt_trichotomy q p with h|h|h
  · linarith only [e,u,fixed_strict hr lp cap slope n.1 h m.2]
  · exact h
  · linarith only [e,u,fixed_strict hr lp cap slope m.1 h n.2]

end Response.Regular

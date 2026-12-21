module

public import Response.SATGraph.Blocks
@[expose] public section

/-!
# Repeated fixed-size cuts

The last, potentially incomplete, block is charged for *every* clause sent
to it. The other blocks only need a marginal binomial law, since the
minimum on a disjoint sum is additive.
-/

open Real Response.SATModel
noncomputable section
namespace Response.SATGraph

private theorem cast_pos {n : ℕ} (h : 0 < n) : 0 < (n:ℝ) := by exact_mod_cast h

theorem tiles {b : ℕ} (hb : 0 < b) (n : ℕ) (h : b ≤ n) (m : ℕ) :
    fixedMean n m ≤ (n:ℝ)/b * thin ((b:ℝ)/n) m (fixedMean b) + (b:ℝ)/n*m := by
  have bp := cast_pos hb
  let : NeZero b := ⟨hb.ne'⟩
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    rcases r.eq_zero_or_pos with e|hr
    · subst r
      rw [Nat.add_zero,div_self bp.ne',thin.full,one_mul]
      exact le_add_of_nonneg_right (by positivity)
    have rp := cast_pos hr
    let : NeZero r := ⟨hr.ne'⟩
    have np := add_pos bp rp
    rw [Nat.cast_add]
    apply (fixed_split b r m).trans
    let p := fraction b r
    let q := fraction r b
    have hp : p = (b:ℝ)/(b+r) := rfl
    have hq : q = (r:ℝ)/(b+r) := by unfold q fraction; rw [add_comm (r:ℝ)]
    have qp : 0 ≤ q := fraction_nn _ _
    have qu : q ≤ 1 := fraction_le _ _
    change thin p m (fixedMean b) + thin q m (fixedMean r) ≤ _
    by_cases hbr : b ≤ r
    · have h' := thin.mono (m := m) qp qu (ih r (by omega) hbr)
      rw [thin.add q m (fun j => (r:ℝ)/b * thin ((b:ℝ)/r) j (fixedMean b))
        (fun j => (b:ℝ)/r*j), thin.scale, thin.compose,
        thin.scale q m ((b:ℝ)/r) (fun j => (j:ℝ)), thin.first] at h'
      rw [show q*((b:ℝ)/r) = p by rw [hp,hq]; field_simp] at h'
      refine (add_le_add le_rfl h').trans_eq ?_
      rw [hq,hp]
      field_simp
      ring
    · have h' := thin.mono (m := m) qp qu (fixedMean_le hr)
      rw [thin.first] at h'
      have h0 : 0 ≤ thin p m (fixedMean b) := by
        rw [← thin.const p m 0]
        exact thin.mono (fraction_nn _ _) (fraction_le _ _) (fixedMean_nonneg b)
      refine (add_le_add le_rfl h').trans (add_le_add ?_ ?_)
      · rw [hp] at h0 ⊢
        exact le_mul_of_one_le_left h0
          ((one_le_div bp).mpr (le_add_of_nonneg_right rp.le))
      · rw [hq,mul_comm]
        have hle : (r:ℝ) ≤ b := by exact_mod_cast (le_of_not_ge hbr)
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle np.le)
          (Nat.cast_nonneg _)

/-- All positive block sizes are allowed. In particular the planted sequence
may have arbitrary gaps, even after imposing complicated divisibility conditions. -/
theorem diameter {b n : ℕ} (hb : 0 < b) (h : b ≤ n) (m r : ℕ) :
    fixedMean n m / n ≤ fixedMean b r / b +
      √(((m:ℝ)/n)/b + ((m:ℝ)/n - (r:ℝ)/b)^2) + (b:ℝ)/n*((m:ℝ)/n) := by
  have bp := cast_pos hb
  have np := cast_pos (hb.trans_le h)
  have h₁ := tiles hb n h m
  have h₂ := thin.fixed_bound hb (show 0 ≤ (b:ℝ)/n by positivity)
    ((div_le_one np).mpr (by exact_mod_cast h)) m r
  have h₃ := h₁.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity)) le_rfl)
  apply (div_le_div_of_nonneg_right h₃ np.le).trans_eq
  let v := (m:ℝ)*((b:ℝ)/n) + ((m:ℝ)*((b:ℝ)/n)-r)^2
  have hnorm : √(((m:ℝ)/n)/b + ((m:ℝ)/n - (r:ℝ)/b)^2) = √v / b := by
    rw [show ((m:ℝ)/n)/b + ((m:ℝ)/n - (r:ℝ)/b)^2 = v / (b:ℝ)^2 by
      unfold v; field_simp, Real.sqrt_div (by unfold v; positivity), Real.sqrt_sq bp.le]
  rw [hnorm]
  unfold v
  field_simp

end Response.SATGraph

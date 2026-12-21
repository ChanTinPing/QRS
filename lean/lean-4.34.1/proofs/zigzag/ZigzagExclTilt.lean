module

public import ZigzagExclDebit
@[expose] public section

/-! Tilting only the largest permitted residual classes.
The coefficient bound uses the original saddle, with no second optimization. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica.Residue
variable {n b k : ℕ}

theorem weighted_egf (V : Block n) (hb : 2 ≤ b) (k : ℕ) (y : ℝ)
    {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i ∈ Ico 1 b, Tilt.monomial y i * w i ≤ Tilt.Z b y) :
    mass V b k (fun D => fair D * w D.card) ≤ majorant V.card b k y := by
  have hz := Tilt.z_pos hb y
  induction k generalizing V with
  | zero =>
    by_cases h : (parts V b 0).Nonempty
    · obtain ⟨P,hP⟩ := h
      have hp := card_eq_zero.mp (mem_filter.mp hP).2.1
      have hv := (mem_filter.mp hP).2.2.1
      have hv : (∅ : Block n) = V := by simpa [hp] using hv
      have he : parts V b 0 = {∅} := by
        ext Q
        rw [mem_singleton]
        exact ⟨fun hq => card_eq_zero.mp (mem_filter.mp hq).2.1,
          by rintro rfl; exact hp ▸ hP⟩
      rw [mass,he,← hv]
      simp [majorant]
    rw [mass,not_nonempty_iff_eq_empty.mp h,sum_empty]
    unfold majorant
    simp
    positivity
  | succ k ih =>
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((k+1:ℕ):ℝ) by positivity)
    refine (step V b k (w := fun D => fair D * w D.card)
      (fun D => mul_nonneg (by unfold fair; positivity) (hw _))).trans ?_
    have hf : ∀ D ∈ blocks V b, D.card ∈ Ico 1 b := fun _ h => (mem_filter.mp h).2
    have hs : ((k+1:ℕ):ℝ) * majorant V.card b (k+1) y =
        majorant V.card b k y * Tilt.Z b y := by
      unfold majorant
      rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
      have := Nat.factorial_pos k
      field_simp
    rw [hs]
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by unfold majorant; positivity))
    rw [mul_sum,← sum_fiberwise_of_maps_to hf]
    apply sum_le_sum
    intro i hi
    have hset : ((blocks V b).filter (fun D => D.card = i)) = powersetCard i V := by
      ext D
      simp only [blocks,mem_filter,mem_powerset,mem_powersetCard]
      grind
    rw [hset]
    by_cases hx : i ≤ V.card
    · rw [← mul_assoc, ← ratio hx, ← card_powersetCard,mul_assoc,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro D hd
      obtain ⟨hd',he⟩ := mem_powersetCard.mp hd
      have hh := ih (V \ D)
      rw [card_sdiff_of_subset hd',he] at hh
      rw [fair,he]
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (hw i)
    have hzero : (powersetCard i V) = ∅ := by
      rw [← card_eq_zero,card_powersetCard]
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero,sum_empty]
    exact mul_nonneg (by unfold majorant; positivity) (mul_nonneg (Tilt.pos y i).le (hw i))


def marker (b : ℕ) (r : ℝ) (i : ℕ) := if i = b then exp (-r) else 1

def discount (b : ℕ) (y r : ℝ) := (1-exp (-r))*Tilt.p (b+1) y b

theorem marker_nn (b : ℕ) (r : ℝ) (i : ℕ) : 0 ≤ marker b r i := by
  unfold marker
  split <;> positivity

theorem marker_sum (hb : 1 ≤ b) (y r : ℝ) :
    (∑ i ∈ Ico 1 (b+1), Tilt.monomial y i * (marker b r i * exp (discount b y r))) ≤
      Tilt.Z (b+1) y := by
  have hz := Tilt.z_pos (by omega : 2 ≤ b+1) y
  have he : (∑ i ∈ Ico 1 (b+1), Tilt.monomial y i * marker b r i) =
      Tilt.Z (b+1) y * (1-discount b y r) := by
    have hx (i : ℕ) : Tilt.monomial y i * marker b r i =
        Tilt.monomial y i - (if i = b then Tilt.monomial y i * (1-exp (-r)) else 0) := by
      unfold marker
      split <;> ring
    simp_rw [hx]
    rw [sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_Ico.mpr ⟨hb,by omega⟩)]
    change Tilt.Z (b+1) y - _ = _
    unfold discount Tilt.p
    field_simp
  simp_rw [← mul_assoc]
  rw [← sum_mul,he,mul_assoc]
  apply mul_le_of_le_one_right hz.le
  have h := add_one_le_exp (-discount b y r)
  rw [Real.exp_neg] at h
  rw [← le_div_iff₀ (exp_pos _),one_div]
  linarith

def marked (b : ℕ) (r : ℝ) (D : Block n) := fair D * marker b r D.card

theorem marked_tilted (V : Block n) (hb : 1 ≤ b) (hk : 1 ≤ k) (hx : 1 ≤ V.card) (y r : ℝ) :
    mass V (b+1) k (marked b r) ≤ V.card *
      exp (Tilt.logWeight (b+1) V.card k y - (k:ℝ)*discount b y r) := by
  have hh := weighted_egf V (by omega : 2 ≤ b+1) k y
    (fun i => mul_nonneg (marker_nn b r i) (exp_pos _).le) (marker_sum hb y r)
  have he : mass V (b+1) k (marked b r) * exp (k*discount b y r) ≤ majorant V.card (b+1) k y := by
    apply le_trans _ hh
    rw [mass,mass,sum_mul]
    apply sum_le_sum
    intro P hp
    simp only [marked,← mul_assoc,prod_mul_distrib,prod_const,(mem_filter.mp hp).2.1,
      Real.exp_natCast_mul]
    exact le_rfl
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  refine he.trans ?_
  have hz := Tilt.z_pos (by omega : 2 ≤ b+1) y
  have hp := Nat.factorial_pos V.card
  have hq := Nat.factorial_pos k
  unfold majorant
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_pow,log_exp,log_mul (by positivity) (by positivity),log_exp]
  unfold Tilt.logWeight Tilt.g Tilt.free
  linarith [(factorial_error hk).1,(factorial_error hx).2]

#print axioms marked_tilted
end Response.Zigzag.Replica.Residue
end

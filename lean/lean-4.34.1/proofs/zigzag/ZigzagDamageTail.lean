module

public import ZigzagTermDamage
@[expose] public section

/-! The probability form of the repair estimate for the interior and
endpoint residual fractions in VII. -/
open Finset Filter Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots

variable {n b : ℕ}

def averageDamageTail (Y : Finset (Label n b)) (V : Block n) (P : Finset (Block n))
    (weight : Equiv.Perm V → Graph n → ℝ) (t : ℝ) : ℝ :=
  (∑ σ : Equiv.Perm V, ∑ X, properBias (internal (rename σ.symm P)) (weight σ) X *
    ∑ G, if t ≤ ((damagedInternal Y (internal (rename σ.symm P)) X G).card:ℝ) then
        repairKernel Y X G else 0) / V.card.factorial

theorem averageDamageTail_le (Y : Finset (Label n b)) (V : Block n) (P : Finset (Block n))
    (weight : Equiv.Perm V → Graph n → ℝ) (nn : ∀ σ X, 0 ≤ weight σ X) {t : ℝ} (ht : 0 < t) :
    averageDamageTail Y V P weight t ≤
      ((∑ σ, meanDamage Y (internal (rename σ.symm P))
        (properBias (internal (rename σ.symm P)) (weight σ))) / V.card.factorial) / t := by
  unfold averageDamageTail
  conv_rhs => rw [div_div, mul_comm (V.card.factorial:ℝ), ← div_div, sum_div]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => damage_tail_le _ _ _ (fun X => ?_) ht)
    (by positivity)
  unfold properBias
  exact div_nonneg (by split <;> first | exact nn σ X | exact le_rfl)
    (sum_nonneg fun G _ => by split <;> first | exact nn σ G | exact le_rfl)

/-- A bad observation allows some admissible monotone term to have a
placement-averaged damage tail above the stated bound. -/
def damageTailExceptional (u b : ℕ → ℕ) (room : (i : ℕ) → Block (u i) → Prop)
    (v w : ℝ) (i : ℕ) : Finset (Graph (u i)) :=
  univ.filter (fun G => ∃ (V : Block (u i)) (P : Finset (Block (u i))) (k : ℕ)
      (weight : Equiv.Perm V → Graph (u i) → ℝ),
    P ∈ parts V (b i) k ∧ room i V ∧ (∀ σ X, 0 ≤ weight σ X) ∧
    (∀ σ X Z, X.val ⊆ Z.val → weight σ X ≤ weight σ Z) ∧
    (u i:ℝ)^(v-w) < averageDamageTail (seen G (b i)) V P weight ((u i:ℝ)^w))

theorem damageTail_window_fraction {u b : ℕ → ℕ} {a v w ρ d : ℝ} (h : Peak u b a)
    (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hρ : (1/2:ℝ) ≤ ρ) (hd : 0 ≤ d) (hd' : d ≤ 1/5)
    (cost : -(29/10:ℝ)*log ρ ≤ d) (hv : max (a-1) d < v) :
    rare (damageTailExceptional u b (fun i V => ρ*u i ≤ ((V.card-b i:ℕ):ℝ)) v w) := by
  refine rare.sub (meanDamage_window_fraction h ha ha' hρ hd hd' cost hv) ?_
  filter_upwards [h.large.eventually (eventually_gt_atTop 0)] with i hi G hG
  obtain ⟨V,P,k,weight,hp,room,nn,mono,high⟩ := (mem_filter.mp hG).2
  refine mem_filter.mpr ⟨mem_univ _,V,P,k,weight,hp,room,nn,mono,?_⟩
  have pos : 0 < (u i:ℝ) := by exact_mod_cast hi
  have ht := rpow_pos_of_pos pos w
  rw [rpow_sub pos] at high
  exact lt_of_not_ge fun low => (not_lt_of_ge ((averageDamageTail_le _ _ _ _ nn ht).trans
    (div_le_div_of_nonneg_right low ht.le))) high

theorem damageTail_interior {u b : ℕ → ℕ} {a v w : ℝ} (h : Peak u b a)
    (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hv : max (a-1) (3/20) < v) :
    rare (damageTailExceptional u b (fun i V => 9499*u i ≤ 10000*V.card) v w) := by
  have cost : -(29/10:ℝ)*log (9497/10000:ℝ) ≤ 3/20 := by
    have bound : 1/(9497/10000:ℝ) ≤ exp (3/58) := by
      exact (by norm_num : 1/(9497/10000:ℝ) ≤ 1+3/58+(3/58)^2/2).trans
        (quadratic_le_exp_of_nonneg (by norm_num))
    have l := log_le_log (by norm_num : 0 < 1/(9497/10000:ℝ)) bound
    rw [log_div one_ne_zero (by norm_num), log_one, zero_sub, log_exp] at l
    linarith
  have short := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<10000)).mul h.small).smaller
    (OrderAt.base h.large) h.large (by norm_num)
  refine rare.sub (damageTail_window_fraction (w:=w) h ha ha' (by norm_num : (1/2:ℝ) ≤ 9497/10000)
    (by norm_num) (by norm_num) cost hv) ?_
  filter_upwards [short] with i small G hG
  obtain ⟨V,P,k,weight,hp,large,nn,mono,high⟩ := (mem_filter.mp hG).2
  refine mem_filter.mpr ⟨mem_univ _,V,P,k,weight,hp,?_,nn,mono,high⟩
  have r : (10000:ℝ)*b i ≤ u i := small.le
  have rnat : 10000*b i ≤ u i := by exact_mod_cast r
  have hcard : b i ≤ V.card := by omega
  have l : (9499:ℝ)*u i ≤ 10000*V.card := by exact_mod_cast large
  change (9497/10000:ℝ)*u i ≤ ((V.card-b i:ℕ):ℝ)
  rw [Nat.cast_sub hcard]
  linarith

/-- At an endpoint, any positive target power is available as the
residual fraction tends to one. -/
theorem damageTail_endpoint {u b : ℕ → ℕ} {v w : ℝ} (h : Peak u b) (hv : 0 < v) :
    ∃ ρ : ℝ, (1/2:ℝ) ≤ ρ ∧ ρ < 1 ∧
      rare (damageTailExceptional u b (fun i V => ρ*u i ≤ ((V.card-b i:ℕ):ℝ)) v w) := by
  let d := min (1/5:ℝ) (v/2)
  have hd : 0 < d := lt_min (by norm_num) (by linarith)
  have hd' : d ≤ 1/5 := min_le_left _ _
  let ρ := 1/(1+d/3)
  have positive : 0 < 1+d/3 := by positivity
  have high : (1/2:ℝ) ≤ ρ := (le_div_iff₀ positive).mpr (by linarith)
  have low : ρ < 1 := (div_lt_iff₀ positive).mpr (by linarith)
  have cost : -(29/10:ℝ)*log ρ ≤ d := by
    have bound := log_le_sub_one_of_pos positive
    unfold ρ
    rw [log_div one_ne_zero positive.ne', log_one, zero_sub]
    linarith
  refine ⟨ρ,high,low,damageTail_window_fraction h le_rfl (by norm_num) high hd.le hd' cost ?_⟩
  have e : d ≤ v/2 := min_le_right _ _
  exact max_lt (by linarith) (by linarith)

end Response.Zigzag.Replica.FibreRepair

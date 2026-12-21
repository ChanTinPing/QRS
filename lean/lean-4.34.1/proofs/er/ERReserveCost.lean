module

public import ERPrefixPrice
public import ERFreshFit
@[expose] public section

/-! At the first late row the reserve fraction is of order
one over the clipping scale. Use its square root as the price per
changed digit in the addition step. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k n l i : ℕ} {A : Type} [Fintype A]

theorem prefix_lower (lo : start (B l) (earlyPairs l i) ≤ n) :
    clipScale i ^ 19 ≤ ((n*B l:ℕ):ℝ) := by
  have early : clipScale i ^ 19 < (earlyPairs l i:ℝ)+1 := by
    rw [clipScale,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
    exact Nat.lt_floor_add_one _
  have size := (start_bounds (h:=earlyPairs l i) (B_pos l)).1.trans (Nat.mul_le_mul_right _ lo)
  have := B_pos l
  exact early.le.trans (by exact_mod_cast (show earlyPairs l i + 1 ≤ n*B l by omega))

theorem reserve_upper (hi : (B l:ℝ) ≤ clipScale i ^ 18) :
    ((2*(hiddenPairs l i+B l):ℕ):ℝ) + ((2*B l:ℕ):ℝ) ≤ 6*clipScale i ^ 18 := by
  have hid : (hiddenPairs l i:ℝ) ≤ clipScale i ^ 18 := by
    rw [clipScale,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
    exact Nat.floor_le (by positivity)
  push_cast
  linarith only [hi,hid]

variable (hd : 0 < d) (π : Stars l A k) (rev : A → A)

theorem reserve_fit (pos : ∀ a, 0 < supply hd π a)
    (lo : start (B l) (earlyPairs l i) ≤ n) (b : LateRow hd π rev i n)
    (hc : 0 < clipScale i) (hi : (B l:ℝ) ≤ clipScale i ^ 18)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ s, 6 ≤ (marginal hd π).w s * C) :
    (b.shorter (suffix_size lo)).trial.Enough (C / clipScale i) := by
  intro z s
  have hx := (abs_le.mp (z.property.1 s)).1
  push_cast at hx
  have hp : 0 ≤ (marginal hd π).w s := (pos s).le
  have lower := mul_le_mul_of_nonneg_right (prefix_lower lo) hp
  rw [Nat.cast_mul] at lower
  have hs : clipScale i ^ 19 * (marginal hd π).w s ≤
      ((Pairing.blank rev (labels z.val.1)).stock s:ℝ) := by
    linarith only [hx,lower,b.room s,Nat.cast_nonneg (α:=ℝ) (B l),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n*B l-hiddenPairs l i)) hp]
  refine (reserve_upper hi).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hs (div_nonneg hC hc.le)))
  rw [← mul_div_assoc,le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left (h s) (pow_nonneg hc.le 19)]

theorem reserve_cost (pos : ∀ a, 0 < supply hd π a) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n : ℕ, ∀ lo : start (B l) (earlyPairs l i) ≤ n, n < N d l i →
      ∀ b : LateRow hd π rev i n, ∃ r₀ : ℝ, 0 ≤ r₀ ∧
        (b.shorter (suffix_size lo)).trial.Enough r₀ ∧
        ((2*B l:ℕ):ℝ)*r₀*(((2*B l:ℕ):ℝ)*(8*Real.sqrt (clipScale i))) ≤ ε := by
  let C := ∑ s, 6 / (marginal hd π).w s
  have pn (s : A) : 0 ≤ 6 / (marginal hd π).w s := div_nonneg (by norm_num) (pos s).le
  have hC : 0 ≤ C := sum_nonneg fun s _ => pn s
  have h (s : A) : 6 ≤ (marginal hd π).w s * C := by
    rw [mul_comm,← div_le_iff₀ (show 0 < (marginal hd π).w s from pos s)]
    exact single_le_sum (f:=fun a => 6 / (marginal hd π).w a) (fun a _ => pn a) (mem_univ s)
  let H : ℝ := ((2*B l:ℕ):ℝ)
  filter_upwards [clip_top.eventually (eventually_gt_atTop (0:ℝ)),
    ((tendsto_pow_atTop (by decide : 18 ≠ 0)).comp clip_top).eventually
      (eventually_ge_atTop (B l:ℝ)),(Real.tendsto_sqrt_atTop.comp clip_top).eventually
      (eventually_ge_atTop (8*H^2*C/ε))] with i hc hi bound
  intro n lo _ b
  refine ⟨C/clipScale i,div_nonneg hC hc.le,reserve_fit hd π rev pos lo b hc hi hC h,?_⟩
  change 8*H^2*C/ε ≤ Real.sqrt (clipScale i) at bound
  have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp bound)
    (Real.sqrt_nonneg (clipScale i))
  rw [mul_right_comm _ ε,Real.mul_self_sqrt hc.le] at hs
  change H*(C/clipScale i)*(H*(8*Real.sqrt (clipScale i))) ≤ ε
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hc]
  linarith only [hs]

#print axioms reserve_cost
end Response.ERLower.Macro

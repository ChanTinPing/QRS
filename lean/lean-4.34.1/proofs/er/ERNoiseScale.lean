module

public import ERShorter
public import ERTariffScale
@[expose] public section

/-! The common prefix dominates the smoothing scale, even at the
earliest admissible step. The enlarged inventory admits both suffixes. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {l i n : ℕ} {A : Type} [Fintype A]

theorem noise_length (lo : start (B l) (earlyPairs l i) ≤ n) (large : 2 ≤ clipScale i) :
    clipScale i ^ 5 ≤ ((n*B l-hiddenPairs l i-B l:ℕ):ℝ)+1 := by
  have early : clipScale i ^ 19 < (earlyPairs l i:ℝ)+1 := by
    rw [clipScale,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
    exact Nat.lt_floor_add_one _
  have hid : (hiddenPairs l i:ℝ) ≤ clipScale i ^ 18 := by
    rw [clipScale,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
    exact Nat.floor_le (by positivity)
  have size := (start_bounds (h:=earlyPairs l i) (B_pos l)).1.trans (Nat.mul_le_mul_right _ lo)
  have el : (earlyPairs l i:ℝ) ≤ ((n*B l-hiddenPairs l i-B l:ℕ):ℝ) + hiddenPairs l i := by
    exact_mod_cast (show earlyPairs l i ≤ n*B l-hiddenPairs l i-B l + hiddenPairs l i by omega)
  have hp : clipScale i ^ 5 ≤ clipScale i ^ 18 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  linarith only [early,hid,el,hp,mul_le_mul_of_nonneg_right large (show 0 ≤ clipScale i ^ 18 by exact pow_nonneg (by linarith) _)]

theorem noise_smoothing (p : Probe.Law A) (pos : ∀ a, 0 < p.w a) (l : ℕ) :
    ∀ᶠ i in atTop, ∀ n : ℕ, start (B l) (earlyPairs l i) ≤ n → ∀ a,
      4*clipScale i / Real.sqrt ((((n*B l-hiddenPairs l i-B l:ℕ):ℝ)+1)*p.w a) ≤
        (clipScale i)⁻¹ := by
  have hp : ∀ᶠ i in atTop, ∀ a, 16 / p.w a ≤ clipScale i :=
    Filter.eventually_all.mpr fun a => clip_top.eventually (eventually_ge_atTop _)
  filter_upwards [hp,clip_top.eventually (eventually_ge_atTop 2)] with i hi large
  intro n lo a
  have ha := pos a
  have hc : 0 < clipScale i := by linarith
  rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ hc]
  apply Real.le_sqrt_of_sq_le
  calc
    _ = clipScale i ^ 4 * 16 := by ring
    _ ≤ clipScale i ^ 4 * (clipScale i * p.w a) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).mp (hi a)) (by positivity)
    _ = clipScale i ^ 5 * p.w a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (noise_length lo large) ha.le

theorem noise_room (p : Probe.Law A) (pos : ∀ a, 0 < p.w a) (l : ℕ) :
    ∀ᶠ i in atTop, ∀ n : ℕ, start (B l) (earlyPairs l i) ≤ n → ∀ s,
      2*radius i + 4*B l ≤
      (2*(((n+1:ℕ):ℝ)*B l)-2*((n*B l-hiddenPairs l i-B l:ℕ):ℝ))*p.w s := by
  have good : ∀ᶠ i in atTop, ∀ a, tolerance i < p.w a / 2 :=
    Filter.eventually_all.mpr fun a => tolerance_limit.eventually
      (gt_mem_nhds (half_pos (pos a)))
  filter_upwards [good,radius_top.eventually (eventually_ge_atTop (2*(B l:ℝ)))] with i hi hb
  intro n lo a
  have size := suffix_size lo
  rw [Nat.cast_sub size.le,Nat.cast_sub (by omega : hiddenPairs l i ≤ n*B l),Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  linarith only [hb,tolerance_bound l i,
    mul_le_mul_of_nonneg_left (hi a).le (Nat.cast_nonneg (α:=ℝ) (hiddenPairs l i)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (B l)) (pos a).le]

#print axioms noise_smoothing
#print axioms noise_room
end Response.ERLower.Macro

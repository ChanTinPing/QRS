module

public import Response.SATModel.IntegerRoot
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

theorem root_tile (t : ℕ) :
    let v := (t:ℝ)/10^20
    let b := (exactRoot (t*10^20):ℝ)/10^20
    b ≤ √v ∧ √v ≤ b + 0.00000000000000000001 := by
  dsimp only
  rw [root_eq]
  have ha : (Nat.sqrt (t*10^20):ℝ)^2 ≤ (t:ℝ)*10^20 :=
    by exact_mod_cast Nat.sqrt_le' (t*10^20)
  have hb : (t:ℝ)*10^20 ≤ ((Nat.sqrt (t*10^20):ℝ)+1)^2 :=
    by exact_mod_cast (Nat.lt_succ_sqrt' (t*10^20)).le
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_sqrt (by positivity),div_pow]
    exact (div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ)≤(10^20)^2)).trans_eq (by ring)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]
    have ht : (0.00000000000000000001:ℝ) = 1/10^20 := by norm_num
    rw [ht,←add_div,div_pow]
    exact (show _ = ((t:ℝ)*10^20)/(10^20)^2 by ring).le.trans
      (div_le_div_of_nonneg_right hb (by norm_num))

theorem cube_rate {u v : ℝ} (hv : 0 ≤ v) (hl : v ≤ u) (hu : u ≤ 1) :
    (√u)^3 ≤ (√v)^3 + 2*(u-v) := by
  have hv' := Real.sqrt_nonneg v
  have he := Real.sqrt_le_sqrt hl
  have hu' := Real.sqrt_le_one.mpr hu
  have hb : (√u)^2 + √u * √v + (√v)^2 ≤ 2 * (√u+√v) := by
    linarith only [mul_le_of_le_one_right (Real.sqrt_nonneg u) hu',
      mul_le_of_le_one_left hv' hu',mul_le_of_le_one_right hv' (he.trans hu'),hv',
      Real.sqrt_nonneg u]
  have hx := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr he)
  linarith only [hx, Real.sq_sqrt hv,Real.sq_sqrt (hv.trans hl)]

theorem power_fee {u : ℝ} {t : ℕ} (h : Below u ((t:ℝ)/10^20) 0.00000000000000000003) :
    (((t*exactRoot (t*10^20):ℕ):ℝ))/10^40 ≤ (√u)^3 ∧
    (√u)^3 ≤ (((t*exactRoot (t*10^20):ℕ):ℝ))/10^40 + 0.00000000000000000007 := by
  let v := (t:ℝ)/10^20
  let b := (exactRoot (t*10^20):ℝ)/10^20
  have ha : (((t*exactRoot (t*10^20):ℕ):ℝ))/10^40 = v*b := by
    rw [Nat.cast_mul]
    unfold v b
    ring
  rw [ha]
  obtain ⟨h₁,h₂⟩ := root_tile t
  have hb : (√v)^3 = v*√v := by rw [pow_succ,Real.sq_sqrt h.low]
  constructor
  · exact (mul_le_mul_of_nonneg_left h₁ h.low).trans (hb.ge.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h.under) 3))
  · have hc := cube_rate h.low h.under h.up
    have hd := mul_le_mul_of_nonneg_left h₂ h.low
    change (√u)^3 ≤ (√v)^3+2*(u-v) at hc
    change v*√v ≤ v*(b+_) at hd
    have hv : v ≤ 1 := h.under.trans h.up
    have hz : u-v ≤ 0.00000000000000000003 := h.cost
    linarith only [hc,hd,hv,hz,hb]

theorem price_scaled {n j : ℕ} {x : ℝ} (hj : j < 12000)
    (hh : (n:ℝ)/10^40 ≤ x ∧ x ≤ (n:ℝ)/10^40 + 0.00000000000000000007) :
    ((n/(j+1):ℕ):ℝ)/10^40 ≤ x/((j:ℝ)+1) ∧
    x/((j:ℝ)+1) ≤ ((n/(j+1):ℕ):ℝ)/10^40 + 0.00000000000000000008/((j:ℝ)+1) := by
  have ha : ((n/(j+1):ℕ):ℝ)*((j:ℝ)+1) ≤ n := by
    exact_mod_cast (Nat.div_mul_le_self n (j+1))
  have hb : (n:ℝ) ≤ ((j:ℝ)+1)*(((n/(j+1):ℕ):ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ n (Nat.succ_pos j)).le
  have hp : (0:ℝ) < (j:ℝ)+1 := by positivity
  have hj' : (j:ℝ) < 12000 := by exact_mod_cast hj
  rw [le_div_iff₀ hp,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  exact ⟨by linarith only [ha,hh.1], by linarith only [hb,hh.2,hj']⟩

theorem addend_fee (j : ℕ) (hj : j < 12000) :
    (enter (j+1):ℝ)/10^40 ≤ rad trial j ^ 3 / ((j:ℝ)+1) ∧
    rad trial j ^ 3 / ((j:ℝ)+1) ≤
      (enter (j+1):ℝ)/10^40+0.00000000000000000008/((j:ℝ)+1) := by
  rw [rad,←hit_coord trial_alive]
  exact price_scaled (n:=ticks (j+1)*exactRoot (ticks (j+1)*10^20))
    hj (power_fee (t:=ticks (j+1)) (tick_below (j+1) hj))

theorem accumulated (n : ℕ) (hn : n ≤ 12000) :
    (interval 0 n:ℝ)/10^40 ≤ ∑ j ∈ range n, rad trial j ^ 3 / ((j:ℝ)+1) ∧
    ∑ j ∈ range n, rad trial j ^ 3 / ((j:ℝ)+1) ≤
      (interval 0 n:ℝ)/10^40+
      0.00000000000000000008*(∑ j ∈ range n, (1:ℝ)/((j:ℝ)+1)) := by
  induction n with
  | zero => simp [interval]
  | succ n ih =>
    have h := ih (by omega)
    have h₁ := addend_fee n hn
    rw [interval,zero_add,Nat.cast_add,sum_range_succ,sum_range_succ,
      mul_add (0.00000000000000000008:ℝ),←mul_div_assoc,mul_one]
    exact ⟨by linarith only [h.1,h₁.1],by linarith only [h.2,h₁.2]⟩

#print axioms accumulated
end Response.SATModel.Field.Mesh

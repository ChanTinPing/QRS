module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ}

theorem log_ratio (hr : Tendsto r f atTop) :
    Tendsto (fun i => log (r i)/(r i:ℝ)) f (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hr)

theorem avoid_limit (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0))
    (x : ι → ℝ) (a : ℕ)
    (hx : Tendsto (fun i => (r i:ℝ)*x i) f (𝓝 (a:ℝ)))
    (err : Tendsto (fun i => ((r i:ℝ)*x i-a)*log (r i)) f (𝓝 0)) :
    Tendsto (fun i => (r i:ℝ)^(2*a)*(1-x i)^(j i)) f (𝓝 1) := by
  have pos : ∀ᶠ i in f, 0 < (r i:ℝ) := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hr).eventually
    (eventually_gt_atTop 0)
  have x0 : Tendsto x f (𝓝 0) := by
    have h := hx.mul ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hr).inv_tendsto_atTop
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [pos] with i p
    dsimp; field_simp
  have xp := x0.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  have xl : Tendsto (fun i => x i*log (r i)) f (𝓝 0) := by
    have h := hx.mul (log_ratio hr)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [pos] with i p
    field_simp
  let A := fun i => (2*a:ℝ)*log (r i) - j i*x i
  have ha : Tendsto A f (𝓝 0) := by
    have h := ((hj.mul hx).neg.sub (err.const_mul 2))
    norm_num at h
    refine h.congr' ?_
    filter_upwards [pos] with i p
    dsimp [A]; field_simp; ring
  have hb : Tendsto (fun i => (A i-2*a*(x i*log (r i)))/(1-x i)) f (𝓝 0) := by
    simpa [Pi.div_def] using (ha.sub (xl.const_mul (2*a:ℝ))).div (x0.const_sub 1) (by norm_num)
  have hz : Tendsto (fun i => (2*a:ℝ)*log (r i)+(j i:ℝ)*log (1-x i)) f (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb ha ?_ ?_
    · filter_upwards [xp] with i p
      have h := sub_pos.mpr p
      have b := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h)
        (Nat.cast_nonneg (α:=ℝ) (j i))
      dsimp [A]
      field_simp at b ⊢
      linarith only [b]
    · filter_upwards [xp] with i p
      dsimp [A]
      linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (sub_pos.mpr p))
        (Nat.cast_nonneg (α:=ℝ) (j i))]
  have e := hz.rexp
  rw [exp_zero] at e
  refine e.congr' ?_
  filter_upwards [pos,xp] with i p q
  rw [exp_add,show (2*a:ℝ) = ((2*a:ℕ):ℝ) by norm_num,exp_natCast_mul,exp_natCast_mul,
    exp_log p,exp_log (sub_pos.mpr q)]

end Response.Regular

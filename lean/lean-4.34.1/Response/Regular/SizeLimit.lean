module

public import Response.Regular.LogScale
public import Response.Regular.CoupledEstimate
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular
variable {ι : Type*} {f : Filter ι} {r j : ι → ℕ} {p : ι → ℝ}

theorem log_sq_small (hr : Tendsto r f atTop) :
    Tendsto (fun i => log (r i)^2/(r i:ℝ)) f (𝓝 0) := by
  have u := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hr)
  have v := u.pow 2
  norm_num at v
  refine v.congr' ?_
  filter_upwards [large_size hr] with i k
  simp only [div_pow,← Real.sqrt_eq_rpow]
  rw [sq_sqrt (Nat.cast_nonneg _)]

theorem square_tail (hr : Tendsto r f atTop) {M : ι → ℝ}
    (hm : Tendsto (fun i => r i*M i/log (r i)) f (𝓝 2)) :
    Tendsto (fun i => exp (log (r i)/2)*r i*M i^2) f (𝓝 0) := by
  have g := (hm.pow 2).mul ((quarter_log hr).pow 2)
  norm_num at g
  refine g.congr' ?_
  filter_upwards [large_size hr] with i k
  have a : 0 < (r i:ℝ) := by linarith
  have b := log_pos k
  have e : exp (log (r i)/2) * exp (log (r i)/4)^2 = (r i:ℝ) := by
    rw [sq,← exp_add,← exp_add,show log (r i)/2+(log (r i)/4+log (r i)/4) =
      log (r i) by ring,exp_log a]
  field_simp
  linarith only [congrArg (fun x => x*(M i)^2) e, e]

def scaledSize (k n : ℕ) (p : ℝ) := weightedSize k n p (log k/2) (2/k)

theorem size_limit (hr : Tendsto r f atTop)
    (hj : Tendsto (fun i => (j i:ℝ)/r i - 2*log (r i)) f (𝓝 0)) (h : InBand r p f)
    (n : ∀ᶠ i in f, 2 ≤ j i) :
    Tendsto (fun i => r i*(j i:ℝ)^2*scaledSize (r i) (j i) (p i)) f (𝓝 72) := by
  obtain ⟨m,b⟩ := moment_normalized hr hj h n
  have u : Tendsto (fun i => r i*secondBound (r i) (j i) (p i)) f (𝓝 0) := by
    have g := b.mul (log_sq_small hr)
    rw [mul_zero] at g
    refine g.congr' ?_
    filter_upwards [large_size hr] with i k
    have x : 0 < (r i:ℝ) := by linarith
    have y := log_pos k
    field_simp
  have a := ((u.const_mul 32).add_const 64).add
    ((((u.mul (log_grows hr).inv_tendsto_atTop).add m).const_mul 4).add
      ((square_tail hr m).const_mul 4))
  norm_num at a
  refine a.congr' ?_
  filter_upwards [large_size hr,n] with i k l
  have x : 0 < (r i:ℝ) := by linarith
  have y := log_pos k
  have z : 0 < (j i:ℝ) := by exact_mod_cast (by omega : 0 < j i)
  unfold scaledSize weightedSize
  dsimp only
  field_simp
  ring

end Response.Regular

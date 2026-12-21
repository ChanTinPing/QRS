module

public import ZigzagSparseExtraction
public import Response.Zigzag.Sum
@[expose] public section

/-! The high-side power window makes the cubic falling-factorial error
and the Poisson variance correction vanish as soon as the phase exceeds
one third. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem sparse_top_rates {u x k b J : ℕ → ℕ} {δ : ℝ} (hu : Tendsto u atTop atTop)
    (hx : OrderAt u (fun i => (x i:ℝ)) 1) (hk : OrderAt u (fun i => (k i:ℝ)) 1)
    (hb : OrderAt u (fun i => (b i:ℝ)) 0) (hJ : OrderAt u (fun i => (J i:ℝ)) (1-δ))
    (hm : OrderAt u (fun i => expected (x i) (b i)) (1+δ)) (phase : 1/3 < δ) :
    Tendsto (fun i => saddleRate (topPoissonMean (x i) (k i) (b i))
      (topTilt (x i) (k i) (b i)) (topQuadratic (x i) (k i) (b i))) atTop (𝓝 0) ∧
    Tendsto (fun i => topPoissonMean (x i) (k i) (b i) *
      (saddleRate (topPoissonMean (x i) (k i) (b i)) (topTilt (x i) (k i) (b i))
        (topQuadratic (x i) (k i) (b i)))^2) atTop (𝓝 0) ∧
    Tendsto (fun i => topExtractionError (x i) (k i) (b i) (J i)) atTop (𝓝 0) := by
  let S i := topPoissonMean (x i) (k i) (b i)
  let β i := topTilt (x i) (k i) (b i)
  let C i := topQuadratic (x i) (k i) (b i)
  let upper i := 2*β i+11*S i*((b i:ℝ)^2/(2*x i)+1/k i)
  have hS : OrderAt u S (1-δ) := by
    have h := (hk.nat 2).div hm
    rw [show (2:ℕ)*(1:ℝ)-(1+δ)=1-δ by push_cast; ring] at h
    exact h.cong (Eventually.of_forall fun i => (topPoissonMean_expected (x i) (k i) (b i)).symm)
  have hβ : OrderAt u β (-δ) := by
    simpa only [β,topTilt,S,show (1-δ)-1 = -δ by ring] using hS.div hk
  have hC₁ := (hb.nat 2).div ((OrderAt.fixed hu (by norm_num : (0:ℝ)<2)).mul hx)
  have hC₂ := (OrderAt.fixed hu (by norm_num : (0:ℝ)<1)).div hk
  have hC := hC₁.add hC₂ hu
  norm_num at hC
  have hr₁ := (OrderAt.fixed hu (by norm_num : (0:ℝ)<2)).mul hβ
  have hr₂ := ((OrderAt.fixed hu (by norm_num : (0:ℝ)<11)).mul hS).mul hC
  rw [zero_add,show 1-δ+(-1:ℝ) = -δ by ring] at hr₂
  have rate : OrderAt u upper (-δ) := by
    simpa only [upper,one_div,zero_add,max_self] using hr₁.add hr₂ hu
  have nS (i : ℕ) : 0 ≤ S i := by unfold S topPoissonMean; positivity
  have hrate (i : ℕ) : 0 ≤ saddleRate (S i) (β i) (C i) := by unfold saddleRate; positivity [nS i]
  have le_rate (i : ℕ) : saddleRate (S i) (β i) (C i) ≤ upper i := by
    unfold saddleRate upper
    have bp : 0 ≤ β i := div_nonneg (nS i) (Nat.cast_nonneg _)
    rw [abs_of_nonneg bp]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity [nS i])
    unfold C topQuadratic
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (rate.zero hu (by linarith)) hrate le_rate, ?_, ?_⟩
  · have v := (hS.mul (rate.nat 2)).zero hu (by push_cast; linarith)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
      (fun i => mul_nonneg (nS i) (sq_nonneg _))
      (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hrate i) (le_rate i) _) (nS i))
  · have a := (((OrderAt.fixed hu (by norm_num : (0:ℝ)<4)).mul (hJ.nat 3)).div (hk.nat 2)).zero hu
      (by push_cast; linarith)
    have d := ((((OrderAt.fixed hu (by norm_num : (0:ℝ)<2)).mul hJ).mul (hb.nat 3)).div (hx.nat 2)).zero hu
      (by push_cast; linarith)
    have c := (((OrderAt.fixed hu (by norm_num : (0:ℝ)<2)).mul ((hb.mul hJ).nat 3)).div (hx.nat 2)).zero hu
      (by push_cast; linarith)
    have e := (hJ.div hk).zero hu (by linarith)
    have f := ((hJ.mul (hb.nat 2)).div ((OrderAt.fixed hu (by norm_num : (0:ℝ)<2)).mul hx)).zero hu
      (by push_cast; linarith)
    simpa only [topExtractionError,Nat.cast_mul,add_zero] using ((((a.add d).add c).add e).add f)

end Response.Zigzag.Replica.FibreRepair
